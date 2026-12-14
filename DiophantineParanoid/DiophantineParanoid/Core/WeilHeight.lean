import DiophantineParanoid.Core.Places

/-!
# Sprint 3 (`AG-00b`): Projective & Affine Weil Height, Liouville Lower Bounds & Northcott on `ℚ`

Paranoid-grade, zero-`sorry` formalization of:
1. **Projective & Affine Multiplicative Weil Height on Arbitrary `PlaceSystem K`**:
   `projWeilHeight P xs` and `weilHeight P α = projWeilHeight P [1, α]`, with support-extension
   invariance (`projHeightOn_congr_support`).
2. **Projective Scaling Invariance (`projWeilHeight_scale_invariant`)**:
   `H_K^D(c • xs) = H_K^D(xs)` for every `c ≠ 0` and non-degenerate `xs`, derived from the
   global Product Formula `∏_v ‖c‖_v^{d_v} = 1`.
3. **Arithmetic Morphism Bounds & Fundamental Liouville Inequalities (`liouville_place_bounds`
   & `liouville_diff_lower_bound`)**:
   - `1 / weilHeight P α ≤ ‖α‖_v^{d_v} ≤ weilHeight P α` for every `α ≠ 0` and `v ∈ M_K`.
   - `H_K^D(α * β) ≤ H_K^D(α) * H_K^D(β)` and `H_K^D(α + β) ≤ C_arch * H_K^D(α) * H_K^D(β)`.
   - `1 / (C_arch * H_K^D(α) * H_K^D(β)) ≤ ‖α + (-β)‖_v^{d_v}` whenever `α + (-β) ≠ 0`.
4. **Closed-Form Height, Constructive Northcott Finiteness & Sharp Liouville Polynomial Bound on `ℚ`**:
   - `rat_weilHeight_eq_max`: `weilHeight ratPlaceSystem q = max(|q.num|, q.den)`.
   - `rat_northcott_complete`: Explicit finite box `ratNorthcottBox B` contains every `q ∈ ℚ`
     with `weilHeight ratPlaceSystem q ≤ B`.
   - `liouville_int_poly_lower_bound`: For any `P ∈ ℤ[X]` of formal degree `d = polyDeg cs`
     and `q ∈ ℚ`, `P(q) ≠ 0 → 1 / (q.den)^d ≤ |P(q)|`.
5. **Paranoid Controls**:
   Exact evaluation on `-12 / 35` (`H = 35`), Northcott box completeness, and formal proof that
   the archimedean factor `2` in Liouville's difference bound is sharp even at the ultrametric
   `2`-adic place (`α = 1, β = -1` gives `|1 - (-1)|_2 = 1/2 < 1 / (H(1) * H(-1)) = 1`).
-/

namespace DiophantineParanoid.Core

/-! ### 1. General Projective & Affine Weil Height on `PlaceSystem K` -/

/-- Projective `D`-th power multiplicative Weil height evaluated over an explicit place list `S`. -/
def projHeightOn {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (S : List P.Place) (xs : List K) : Rat :=
  listProd (S.map (fun v => ratPow (listMaxNonneg (xs.map (P.normAt v))) (P.localDegree v)))

/-- Canonical projective multiplicative Weil height `H_K^D(xs)` over `P.supportOf xs`. -/
def projWeilHeight {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (xs : List K) : Rat :=
  projHeightOn P (P.supportOf xs) xs

/-- Canonical affine multiplicative Weil height `H_K^D(α) = H_K^D([1, α])`. -/
def weilHeight {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (α : K) : Rat :=
  projWeilHeight P [1, α]

/-- Outside a complete place support for a non-degenerate tuple `xs`, the local max norm is `1`. -/
theorem localMax_eq_one_outside_support {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) {xs : List K} (hnondeg : ∃ x₀ ∈ xs, x₀ ≠ 0)
    {v : P.Place} (hout : ∀ x ∈ xs, x ≠ 0 → P.normAt v x = 1) :
    listMaxNonneg (xs.map (P.normAt v)) = 1 := by
  rcases hnondeg with ⟨x₀, hx₀_mem, hx₀_ne⟩
  have hle : listMaxNonneg (xs.map (P.normAt v)) ≤ 1 := by
    refine listMaxNonneg_le (by decide) ?_
    intro r hr
    rcases List.mem_map.mp hr with ⟨x, hx_mem, rfl⟩
    by_cases hx0 : x = 0
    · subst hx0
      rw [P.normAt_zero v]
      decide
    · rw [hout x hx_mem hx0]
      exact Rat.le_refl
  have hge : (1 : Rat) ≤ listMaxNonneg (xs.map (P.normAt v)) := by
    have h1 : P.normAt v x₀ = 1 := hout x₀ hx₀_mem hx₀_ne
    rw [← h1]
    exact mem_le_listMaxNonneg (List.mem_map.mpr ⟨x₀, hx₀_mem, rfl⟩)
  grind

/-- Product over a `Nodup` list `S` equals product over any superset `Nodup` list `T` whenever
`f v = 1` for all `v ∈ T` with `v ∉ S`. -/
theorem listProd_eq_of_subset_ones {α : Type} [DecidableEq α]
    {S T : List α} (hS : S.Nodup) (hT : T.Nodup)
    (hsub : ∀ v ∈ S, v ∈ T)
    (f : α → Rat) (hone : ∀ v ∈ T, v ∉ S → f v = 1) :
    listProd (S.map f) = listProd (T.map f) := by
  induction S generalizing T with
  | nil =>
    have hmap : T.map f = T.map (fun _ => (1 : Rat)) := by
      refine List.map_congr_left ?_
      intro v hv
      exact hone v hv (fun h => by cases h)
    rw [List.map_nil, listProd_nil, hmap, listProd_map_one]
  | cons a rest ih =>
    rcases List.nodup_cons.mp hS with ⟨ha_not_rest, hrest_nd⟩
    have ha_T : a ∈ T := hsub a List.mem_cons_self
    rw [listProd_remove_elem T a hT ha_T f]
    simp only [List.map_cons, listProd_cons]
    have hT_erase_nd : (T.erase a).Nodup := hT.erase a
    have hsub_rest : ∀ v ∈ rest, v ∈ T.erase a := by
      intro v hv
      have hva : v ≠ a := fun heq => ha_not_rest (heq ▸ hv)
      exact (List.mem_erase_of_ne hva).mpr (hsub v (List.mem_cons_of_mem a hv))
    have hone_rest : ∀ v ∈ T.erase a, v ∉ rest → f v = 1 := by
      intro v hv_erase hv_not_rest
      have hv_T : v ∈ T := List.mem_of_mem_erase hv_erase
      have hva : v ≠ a := fun heq => not_mem_erase_of_nodup hT a (heq ▸ hv_erase)
      have hv_not_S : v ∉ a :: rest := by
        intro hmem
        cases List.mem_cons.mp hmem with
        | inl h => exact hva h
        | inr h => exact hv_not_rest h
      exact hone v hv_T hv_not_S
    rw [ih hrest_nd hT_erase_nd hsub_rest hone_rest]

/-- **Support-Extension Invariance**: Any two duplicate-free complete place lists `S₁` and `S₂`
yield the exact same projective Weil height on a non-degenerate coordinate list `xs`. -/
theorem projHeightOn_congr_support {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) {xs : List K} (hnondeg : ∃ x₀ ∈ xs, x₀ ≠ 0)
    {S₁ S₂ : List P.Place} (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup)
    (hsupp₁ : ∀ x ∈ xs, x ≠ 0 → ∀ v, v ∉ S₁ → P.normAt v x = 1)
    (hsupp₂ : ∀ x ∈ xs, x ≠ 0 → ∀ v, v ∉ S₂ → P.normAt v x = 1) :
    projHeightOn P S₁ xs = projHeightOn P S₂ xs := by
  letI : DecidableEq P.Place := P.decEqPlace
  let T := dedupList (S₁ ++ S₂)
  have hT_nd : T.Nodup := dedupList_nodup (S₁ ++ S₂)
  let f : P.Place → Rat := fun v =>
    ratPow (listMaxNonneg (xs.map (P.normAt v))) (P.localDegree v)
  have h1 : listProd (S₁.map f) = listProd (T.map f) := by
    refine listProd_eq_of_subset_ones hnd₁ hT_nd ?_ f ?_
    · intro v hv
      exact (mem_dedupList_iff (S₁ ++ S₂) v).mpr (List.mem_append_left S₂ hv)
    · intro v _ hv_not
      unfold f
      rw [localMax_eq_one_outside_support P hnondeg (fun x hx hne => hsupp₁ x hx hne v hv_not)]
      exact ratPow_one_base (P.localDegree v)
  have h2 : listProd (S₂.map f) = listProd (T.map f) := by
    refine listProd_eq_of_subset_ones hnd₂ hT_nd ?_ f ?_
    · intro v hv
      exact (mem_dedupList_iff (S₁ ++ S₂) v).mpr (List.mem_append_right S₁ hv)
    · intro v _ hv_not
      unfold f
      rw [localMax_eq_one_outside_support P hnondeg (fun x hx hne => hsupp₂ x hx hne v hv_not)]
      exact ratPow_one_base (P.localDegree v)
  unfold projHeightOn
  change listProd (S₁.map f) = listProd (S₂.map f)
  rw [h1, h2]

/-- **Projective Scaling Invariance (`H_K^D(c • xs) = H_K^D(xs)`)**:
For any nonzero scalar `c ∈ K` (such that `c * x₀ ≠ 0` on a nonzero witness `x₀ ∈ xs`,
automatic in any domain/field), scaling every projective coordinate by `c` leaves
`projWeilHeight` invariant. -/
theorem projWeilHeight_scale_invariant {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (c : K) (hc : c ≠ 0) (xs : List K)
    {x₀ : K} (hx₀_mem : x₀ ∈ xs) (hx₀_ne : x₀ ≠ 0) (hcx₀_ne : c * x₀ ≠ 0) :
    projWeilHeight P (xs.map (fun x => c * x)) = projWeilHeight P xs := by
  let allElems : List K := c :: (xs ++ xs.map (fun x => c * x))
  let S : List P.Place := P.supportOf allElems
  have hS_nd : S.Nodup := P.supportOf_nodup allElems
  have hnondeg_xs : ∃ y ∈ xs, y ≠ 0 := ⟨x₀, hx₀_mem, hx₀_ne⟩
  have hnondeg_cxs : ∃ y ∈ xs.map (fun x => c * x), y ≠ 0 :=
    ⟨c * x₀, List.mem_map.mpr ⟨x₀, hx₀_mem, rfl⟩, hcx₀_ne⟩
  have hleft : projWeilHeight P (xs.map (fun x => c * x)) =
      projHeightOn P S (xs.map (fun x => c * x)) := by
    apply projHeightOn_congr_support P hnondeg_cxs (P.supportOf_nodup _) hS_nd
    · intro y hy hne v hv
      exact P.normAt_eq_one_of_not_mem_supportOf hy hne hv
    · intro y hy hne v hv
      have hmem : y ∈ allElems := List.mem_cons_of_mem c (List.mem_append_right xs hy)
      exact P.normAt_eq_one_of_not_mem_supportOf hmem hne hv
  have hright : projWeilHeight P xs = projHeightOn P S xs := by
    apply projHeightOn_congr_support P hnondeg_xs (P.supportOf_nodup _) hS_nd
    · intro y hy hne v hv
      exact P.normAt_eq_one_of_not_mem_supportOf hy hne hv
    · intro y hy hne v hv
      have hmem : y ∈ allElems := List.mem_cons_of_mem c (List.mem_append_left _ hy)
      exact P.normAt_eq_one_of_not_mem_supportOf hmem hne hv
  rw [hleft, hright]
  unfold projHeightOn
  have hmap_eq :
      S.map (fun v =>
        ratPow (listMaxNonneg ((xs.map (fun x => c * x)).map (P.normAt v))) (P.localDegree v)) =
      S.map (fun v =>
        ratPow (P.normAt v c) (P.localDegree v) *
        ratPow (listMaxNonneg (xs.map (P.normAt v))) (P.localDegree v)) := by
    refine List.map_congr_left ?_
    intro v _
    have hcomp : (xs.map (fun x => c * x)).map (P.normAt v) =
        xs.map (fun x => P.normAt v c * P.normAt v x) := by
      rw [List.map_map]
      refine List.map_congr_left ?_
      intro x _
      exact P.normAt_mul v c x
    rw [hcomp, listMaxNonneg_map_mul xs (P.normAt_nonneg v c), ratPow_mul_distrib]
  rw [hmap_eq, listProd_map_mul]
  have hpf : listProd (S.map (fun v => ratPow (P.normAt v c) (P.localDegree v))) = 1 := by
    apply P.product_formula hc hS_nd
    intro v hv_ne
    apply Classical.byContradiction
    intro hv_not
    exact hv_ne (P.normAt_eq_one_of_not_mem_supportOf List.mem_cons_self hc hv_not)
  rw [hpf]
  grind

/-- Affine Weil height is always `≥ 1` (assuming `1 ≠ (0 : K)`). -/
theorem weilHeight_ge_one {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (_hone : (1 : K) ≠ 0) (α : K) :
    (1 : Rat) ≤ weilHeight P α := by
  unfold weilHeight projWeilHeight projHeightOn
  have h1 : (1 : Rat) = listProd ((P.supportOf [1, α]).map (fun _ => (1 : Rat))) :=
    (listProd_map_one _).symm
  rw [h1]
  refine listProd_map_mono (P.supportOf [1, α]) _ _ (fun _ _ => by decide) ?_
  intro v _
  have hloc : (1 : Rat) ≤ listMaxNonneg ([1, α].map (P.normAt v)) := by
    have hmem : P.normAt v 1 ∈ [1, α].map (P.normAt v) :=
      List.mem_map.mpr ⟨1, List.mem_cons_self, rfl⟩
    have hle := mem_le_listMaxNonneg hmem
    rw [P.normAt_one v] at hle
    exact hle
  have hpow := ratPow_mono (by decide) hloc (P.localDegree v)
  rw [ratPow_one_base] at hpow
  exact hpow

/-- Negation invariance of affine Weil height: `H_K^D(-α) = H_K^D(α)`. -/
theorem weilHeight_neg {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (hone : (1 : K) ≠ 0) (α : K) :
    weilHeight P (-α) = weilHeight P α := by
  let S := P.supportOf ([1, α, -α])
  have hS_nd : S.Nodup := P.supportOf_nodup _
  have hnondeg1 : ∃ x₀ ∈ ([1, -α] : List K), x₀ ≠ 0 := ⟨1, List.mem_cons_self, hone⟩
  have hnondeg2 : ∃ x₀ ∈ ([1, α] : List K), x₀ ≠ 0 := ⟨1, List.mem_cons_self, hone⟩
  have hl : weilHeight P (-α) = projHeightOn P S [1, -α] := by
    apply projHeightOn_congr_support P hnondeg1 (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv
      exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hmem : x ∈ ([1, α, -α] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem α List.mem_cons_self)
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hmem hne hv
  have hr : weilHeight P α = projHeightOn P S [1, α] := by
    apply projHeightOn_congr_support P hnondeg2 (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv
      exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hmem : x ∈ ([1, α, -α] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 List.mem_cons_self
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hmem hne hv
  rw [hl, hr]
  unfold projHeightOn
  have hmap : S.map (fun v => ratPow (listMaxNonneg ([1, -α].map (P.normAt v))) (P.localDegree v)) =
      S.map (fun v => ratPow (listMaxNonneg ([1, α].map (P.normAt v))) (P.localDegree v)) := by
    refine List.map_congr_left ?_
    intro v _
    simp [P.normAt_neg v α]
  rw [hmap]

/-- **Fundamental Liouville Single-Element Place Bounds on `PlaceSystem K`**:
For any nonzero `α ∈ K` and any place `v ∈ M_K`,
`1 / weilHeight P α ≤ ‖α‖_v^{d_v} ≤ weilHeight P α`. -/
theorem liouville_place_bounds {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (hone : (1 : K) ≠ 0) {α : K} (hα : α ≠ 0) (v : P.Place) :
    (1 : Rat) / weilHeight P α ≤ ratPow (P.normAt v α) (P.localDegree v) ∧
    ratPow (P.normAt v α) (P.localDegree v) ≤ weilHeight P α := by
  letI : DecidableEq P.Place := P.decEqPlace
  let S := dedupList (v :: P.supportOf [1, α])
  have hS_nd : S.Nodup := dedupList_nodup _
  have hv_S : v ∈ S := (mem_dedupList_iff _ v).mpr List.mem_cons_self
  have hnondeg : ∃ x₀ ∈ ([1, α] : List K), x₀ ≠ 0 := ⟨1, List.mem_cons_self, hone⟩
  have hH_eq : weilHeight P α = projHeightOn P S [1, α] := by
    apply projHeightOn_congr_support P hnondeg (P.supportOf_nodup _) hS_nd
    · intro x hx hne w hw
      exact P.normAt_eq_one_of_not_mem_supportOf hx hne hw
    · intro x hx hne w hw
      have hw' : w ∉ P.supportOf [1, α] := fun hm =>
        hw ((mem_dedupList_iff _ w).mpr (List.mem_cons_of_mem v hm))
      exact P.normAt_eq_one_of_not_mem_supportOf hx hne hw'
  let locMax : P.Place → Rat := fun w =>
    ratPow (listMaxNonneg ([1, α].map (P.normAt w))) (P.localDegree w)
  have hloc_ge1 : ∀ w, (1 : Rat) ≤ locMax w := by
    intro w
    unfold locMax
    have hmem : P.normAt w 1 ∈ [1, α].map (P.normAt w) :=
      List.mem_map.mpr ⟨1, List.mem_cons_self, rfl⟩
    have hle := mem_le_listMaxNonneg hmem
    rw [P.normAt_one w] at hle
    have hp := ratPow_mono (by decide) hle (P.localDegree w)
    rw [ratPow_one_base] at hp
    exact hp
  have hloc_ge_norm : ∀ w, ratPow (P.normAt w α) (P.localDegree w) ≤ locMax w := by
    intro w
    unfold locMax
    have hmem : P.normAt w α ∈ [1, α].map (P.normAt w) :=
      List.mem_map.mpr ⟨α, List.mem_cons_of_mem 1 List.mem_cons_self, rfl⟩
    exact ratPow_mono (P.normAt_nonneg w α) (mem_le_listMaxNonneg hmem) (P.localDegree w)
  have hH_decomp : weilHeight P α = locMax v * listProd ((S.erase v).map locMax) := by
    rw [hH_eq]
    unfold projHeightOn
    exact listProd_remove_elem S v hS_nd hv_S locMax
  have hrest_ge1 : (1 : Rat) ≤ listProd ((S.erase v).map locMax) := by
    have h1 : (1 : Rat) = listProd ((S.erase v).map (fun _ => (1 : Rat))) :=
      (listProd_map_one _).symm
    rw [h1]
    exact listProd_map_mono (S.erase v) _ _ (fun _ _ => by decide) (fun w _ => hloc_ge1 w)
  have hupper : ratPow (P.normAt v α) (P.localDegree v) ≤ weilHeight P α := by
    rw [hH_decomp]
    have h1 : ratPow (P.normAt v α) (P.localDegree v) * 1 ≤
        locMax v * listProd ((S.erase v).map locMax) :=
      rat_mul_le_mul (hloc_ge_norm v) hrest_ge1
        (ratPow_nonneg (P.normAt_nonneg v α) _) (by grind)
    grind
  have hpf : listProd (S.map (fun w => ratPow (P.normAt w α) (P.localDegree w))) = 1 := by
    apply P.product_formula hα hS_nd
    intro w hw_ne
    apply Classical.byContradiction
    intro hw_not
    have hw_not' : w ∉ P.supportOf [1, α] := fun hm =>
      hw_not ((mem_dedupList_iff _ w).mpr (List.mem_cons_of_mem v hm))
    exact hw_ne (P.normAt_eq_one_of_not_mem_supportOf
      (List.mem_cons_of_mem 1 List.mem_cons_self) hα hw_not')
  rw [listProd_remove_elem S v hS_nd hv_S] at hpf
  have herase_le : listProd ((S.erase v).map (fun w => ratPow (P.normAt w α) (P.localDegree w))) ≤
      listProd ((S.erase v).map locMax) :=
    listProd_map_mono (S.erase v) _ _
      (fun w _ => ratPow_nonneg (P.normAt_nonneg w α) _)
      (fun w _ => hloc_ge_norm w)
  have hv_pos : (0 : Rat) < ratPow (P.normAt v α) (P.localDegree v) :=
    ratPow_pos (P.normAt_pos v hα) (P.localDegree v)
  have hH_ge1 : (1 : Rat) ≤ weilHeight P α := weilHeight_ge_one P hone α
  have hH_pos : (0 : Rat) < weilHeight P α := by grind
  have hlower : (1 : Rat) / weilHeight P α ≤ ratPow (P.normAt v α) (P.localDegree v) := by
    apply rat_div_le_of_le_mul hH_pos
    rw [hH_decomp, ← hpf]
    have h1 : listProd ((S.erase v).map (fun w => ratPow (P.normAt w α) (P.localDegree w))) ≤
        locMax v * listProd ((S.erase v).map locMax) := by
      have hm : 1 * listProd ((S.erase v).map locMax) ≤
          locMax v * listProd ((S.erase v).map locMax) :=
        rat_mul_le_mul_of_nonneg_right (hloc_ge1 v) (by grind)
      have _ := herase_le
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left h1
      (show (0 : Rat) ≤ ratPow (P.normAt v α) (P.localDegree v) by grind)
    grind
  exact ⟨hlower, hupper⟩

/-- Local binary max helper: `listMaxNonneg [1, r] = ratMax 1 r`. -/
theorem listMaxNonneg_pair_one {r : Rat} (hr : (0 : Rat) ≤ r) :
    listMaxNonneg [1, r] = ratMax 1 r := by
  have hr0 : ratMax r 0 = r := by
    unfold ratMax
    split <;> grind
  change ratMax 1 (ratMax r 0) = ratMax 1 r
  rw [hr0]

/-- Multiplicative submultiplicativity of affine Weil height:
`H_K^D(α * β) ≤ H_K^D(α) * H_K^D(β)`. -/
theorem weilHeight_mul_le {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (hone : (1 : K) ≠ 0) (α β : K) :
    weilHeight P (α * β) ≤ weilHeight P α * weilHeight P β := by
  let S := P.supportOf [1, α, β, α * β]
  have hS_nd : S.Nodup := P.supportOf_nodup _
  have h1 : weilHeight P (α * β) = projHeightOn P S [1, α * β] := by
    apply projHeightOn_congr_support P ⟨1, List.mem_cons_self, hone⟩ (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv; exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hm : x ∈ ([1, α, β, α * β] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem α (List.mem_cons_of_mem β List.mem_cons_self))
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hm hne hv
  have h2 : weilHeight P α = projHeightOn P S [1, α] := by
    apply projHeightOn_congr_support P ⟨1, List.mem_cons_self, hone⟩ (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv; exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hm : x ∈ ([1, α, β, α * β] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 List.mem_cons_self
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hm hne hv
  have h3 : weilHeight P β = projHeightOn P S [1, β] := by
    apply projHeightOn_congr_support P ⟨1, List.mem_cons_self, hone⟩ (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv; exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hm : x ∈ ([1, α, β, α * β] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem α List.mem_cons_self)
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hm hne hv
  rw [h1, h2, h3]
  unfold projHeightOn
  rw [← listProd_map_mul]
  refine listProd_map_mono S _ _
    (fun v _ => ratPow_nonneg (listMaxNonneg_nonneg (fun r hr => by
      rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
      exact P.normAt_nonneg v x)) _) ?_
  intro v _
  rw [← ratPow_mul_distrib]
  refine ratPow_mono (listMaxNonneg_nonneg (fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact P.normAt_nonneg v x)) ?_ (P.localDegree v)
  simp only [List.map_cons, List.map_nil, P.normAt_one v, P.normAt_mul v α β]
  rw [listMaxNonneg_pair_one (Rat.mul_nonneg (P.normAt_nonneg v α) (P.normAt_nonneg v β)),
      listMaxNonneg_pair_one (P.normAt_nonneg v α),
      listMaxNonneg_pair_one (P.normAt_nonneg v β)]
  have ha_nn : (0 : Rat) ≤ P.normAt v α := P.normAt_nonneg v α
  have hb_nn : (0 : Rat) ≤ P.normAt v β := P.normAt_nonneg v β
  have h1a : (1 : Rat) ≤ ratMax 1 (P.normAt v α) := le_ratMax_left _ _
  have h1b : (1 : Rat) ≤ ratMax 1 (P.normAt v β) := le_ratMax_left _ _
  have ha_le : P.normAt v α ≤ ratMax 1 (P.normAt v α) := le_ratMax_right _ _
  have hb_le : P.normAt v β ≤ ratMax 1 (P.normAt v β) := le_ratMax_right _ _
  have _ := hb_nn
  apply ratMax_le
  · have hm := rat_mul_le_mul h1a h1b (by decide) (by grind)
    grind
  · exact rat_mul_le_mul ha_le hb_le ha_nn (by grind)

/-- Global archimedean triangle constant `∏_{v ∈ P.supportOf [1]} c_v^{d_v}` of `PlaceSystem K`. -/
def globalArchFactor {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) : Rat :=
  listProd ((P.supportOf [1]).map (fun v => ratPow (P.triangleFactor v) (P.localDegree v)))

/-- `globalArchFactor P` is invariant when computed over any `Nodup` list `S` outside which
`P.triangleFactor v = 1`. -/
theorem globalArchFactor_eq_on {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) {S : List P.Place} (hS : S.Nodup)
    (hout : ∀ v, v ∉ S → P.triangleFactor v = 1) :
    globalArchFactor P =
      listProd (S.map (fun v => ratPow (P.triangleFactor v) (P.localDegree v))) := by
  letI : DecidableEq P.Place := P.decEqPlace
  let T := dedupList (P.supportOf [1] ++ S)
  have hT : T.Nodup := dedupList_nodup _
  let f : P.Place → Rat := fun v => ratPow (P.triangleFactor v) (P.localDegree v)
  have h1 : listProd ((P.supportOf [1]).map f) = listProd (T.map f) := by
    refine listProd_eq_of_subset_ones (P.supportOf_nodup [1]) hT ?_ f ?_
    · intro v hv
      exact (mem_dedupList_iff _ v).mpr (List.mem_append_left S hv)
    · intro v _ hv_not
      unfold f
      rw [P.triangleFactor_eq_one_of_not_mem_supportOf hv_not, ratPow_one_base]
  have h2 : listProd (S.map f) = listProd (T.map f) := by
    refine listProd_eq_of_subset_ones hS hT ?_ f ?_
    · intro v hv
      exact (mem_dedupList_iff _ v).mpr (List.mem_append_right _ hv)
    · intro v _ hv_not
      unfold f
      rw [hout v hv_not, ratPow_one_base]
  unfold globalArchFactor
  change listProd ((P.supportOf [1]).map f) = listProd (S.map f)
  rw [h1, h2]

/-- `1 ≤ globalArchFactor P`. -/
theorem globalArchFactor_ge_one {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) : (1 : Rat) ≤ globalArchFactor P := by
  unfold globalArchFactor
  have h1 : (1 : Rat) = listProd ((P.supportOf [1]).map (fun _ => (1 : Rat))) :=
    (listProd_map_one _).symm
  rw [h1]
  refine listProd_map_mono (P.supportOf [1]) _ _ (fun _ _ => by decide) ?_
  intro v _
  have hp := ratPow_mono (by decide) (P.triangleFactor_ge_one v) (P.localDegree v)
  rw [ratPow_one_base] at hp
  exact hp

/-- Additive height triangle inequality:
`H_K^D(α + β) ≤ globalArchFactor P * H_K^D(α) * H_K^D(β)`. -/
theorem weilHeight_add_le {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (hone : (1 : K) ≠ 0) (α β : K) :
    weilHeight P (α + β) ≤ globalArchFactor P * weilHeight P α * weilHeight P β := by
  let S := P.supportOf [1, α, β, α + β]
  have hS_nd : S.Nodup := P.supportOf_nodup _
  have h1 : weilHeight P (α + β) = projHeightOn P S [1, α + β] := by
    apply projHeightOn_congr_support P ⟨1, List.mem_cons_self, hone⟩ (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv; exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hm : x ∈ ([1, α, β, α + β] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem α (List.mem_cons_of_mem β List.mem_cons_self))
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hm hne hv
  have h2 : weilHeight P α = projHeightOn P S [1, α] := by
    apply projHeightOn_congr_support P ⟨1, List.mem_cons_self, hone⟩ (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv; exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hm : x ∈ ([1, α, β, α + β] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 List.mem_cons_self
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hm hne hv
  have h3 : weilHeight P β = projHeightOn P S [1, β] := by
    apply projHeightOn_congr_support P ⟨1, List.mem_cons_self, hone⟩ (P.supportOf_nodup _) hS_nd
    · intro x hx hne v hv; exact P.normAt_eq_one_of_not_mem_supportOf hx hne hv
    · intro x hx hne v hv
      have hm : x ∈ ([1, α, β, α + β] : List K) := by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => subst h2; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem α List.mem_cons_self)
          | inr h2 => cases h2
      exact P.normAt_eq_one_of_not_mem_supportOf hm hne hv
  have harch : globalArchFactor P =
      listProd (S.map (fun v => ratPow (P.triangleFactor v) (P.localDegree v))) :=
    globalArchFactor_eq_on P hS_nd (fun _ hv => P.triangleFactor_eq_one_of_not_mem_supportOf hv)
  rw [h1, h2, h3, harch]
  unfold projHeightOn
  rw [← listProd_map_mul, ← listProd_map_mul]
  refine listProd_map_mono S _ _
    (fun v _ => ratPow_nonneg (listMaxNonneg_nonneg (fun r hr => by
      rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
      exact P.normAt_nonneg v x)) _) ?_
  intro v _
  rw [← ratPow_mul_distrib, ← ratPow_mul_distrib]
  refine ratPow_mono (listMaxNonneg_nonneg (fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact P.normAt_nonneg v x)) ?_ (P.localDegree v)
  simp only [List.map_cons, List.map_nil, P.normAt_one v]
  rw [listMaxNonneg_pair_one (P.normAt_nonneg v (α + β)),
      listMaxNonneg_pair_one (P.normAt_nonneg v α),
      listMaxNonneg_pair_one (P.normAt_nonneg v β)]
  have hc_ge1 : (1 : Rat) ≤ P.triangleFactor v := P.triangleFactor_ge_one v
  have h1a : (1 : Rat) ≤ ratMax 1 (P.normAt v α) := le_ratMax_left _ _
  have h1b : (1 : Rat) ≤ ratMax 1 (P.normAt v β) := le_ratMax_left _ _
  have ha_le : P.normAt v α ≤ ratMax 1 (P.normAt v α) := le_ratMax_right _ _
  have hb_le : P.normAt v β ≤ ratMax 1 (P.normAt v β) := le_ratMax_right _ _
  have hprod_ge1 : (1 : Rat) ≤ ratMax 1 (P.normAt v α) * ratMax 1 (P.normAt v β) := by
    have hm := rat_mul_le_mul h1a h1b (by decide) (by grind)
    grind
  apply ratMax_le
  · have hm := rat_mul_le_mul hc_ge1 hprod_ge1 (by decide) (by grind)
    grind
  · have htri : P.normAt v (α + β) ≤
        P.triangleFactor v * ratMax (P.normAt v α) (P.normAt v β) := P.normAt_add_le_max v α β
    have hmax_le : ratMax (P.normAt v α) (P.normAt v β) ≤
        ratMax 1 (P.normAt v α) * ratMax 1 (P.normAt v β) := by
      apply ratMax_le
      · have hm := rat_mul_le_mul ha_le h1b (P.normAt_nonneg v α) (by grind)
        grind
      · have hm := rat_mul_le_mul h1a hb_le (by decide) (by grind)
        grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hmax_le
      (show (0 : Rat) ≤ P.triangleFactor v by grind)
    have _ := htri
    grind

/-- **Global Liouville Difference Lower Bound on `PlaceSystem K`**:
Whenever `α + (-β) ≠ 0`, at every place `v ∈ M_K`,
`1 / (globalArchFactor P * weilHeight P α * weilHeight P β) ≤ ‖α + (-β)‖_v^{d_v}`. -/
theorem liouville_diff_lower_bound {K : Type} [Zero K] [One K] [Add K] [Neg K] [Mul K]
    (P : PlaceSystem K) (hone : (1 : K) ≠ 0) {α β : K}
    (hdiff : α + (-β) ≠ 0) (v : P.Place) :
    (1 : Rat) / (globalArchFactor P * weilHeight P α * weilHeight P β) ≤
      ratPow (P.normAt v (α + (-β))) (P.localDegree v) := by
  have hplace := (liouville_place_bounds P hone hdiff v).1
  have hadd := weilHeight_add_le P hone α (-β)
  rw [weilHeight_neg P hone β] at hadd
  have hHdiff_ge1 : (1 : Rat) ≤ weilHeight P (α + (-β)) := weilHeight_ge_one P hone _
  have hHa_ge1 : (1 : Rat) ≤ weilHeight P α := weilHeight_ge_one P hone α
  have hHb_ge1 : (1 : Rat) ≤ weilHeight P β := weilHeight_ge_one P hone β
  have hCa_ge1 : (1 : Rat) ≤ globalArchFactor P := globalArchFactor_ge_one P
  have hHdiff_pos : (0 : Rat) < weilHeight P (α + (-β)) := by grind
  have hdenom_pos : (0 : Rat) < globalArchFactor P * weilHeight P α * weilHeight P β := by
    have hp1 := rat_mul_pos (show (0 : Rat) < globalArchFactor P by grind)
      (show (0 : Rat) < weilHeight P α by grind)
    exact rat_mul_pos hp1 (show (0 : Rat) < weilHeight P β by grind)
  have hfrac : (1 : Rat) / (globalArchFactor P * weilHeight P α * weilHeight P β) ≤
      (1 : Rat) / weilHeight P (α + (-β)) := by
    apply rat_div_le_of_le_mul hdenom_pos
    have hmul := Rat.mul_le_mul_of_nonneg_left hadd
      (show (0 : Rat) ≤ (1 : Rat) / weilHeight P (α + (-β)) by
        rw [Rat.div_def]
        have hp := rat_inv_pos hHdiff_pos
        grind)
    have hlhs : ((1 : Rat) / weilHeight P (α + (-β))) * weilHeight P (α + (-β)) = 1 := by
      rw [Rat.div_def]
      have hne : weilHeight P (α + (-β)) ≠ 0 := by grind
      have hinv := Rat.inv_mul_cancel (weilHeight P (α + (-β))) hne
      grind
    rw [hlhs] at hmul
    exact hmul
  exact Rat.le_trans hfrac hplace

/-! ### 2. Closed-Form Height, Northcott Finiteness & Sharp Liouville Polynomial Bound on `ℚ` -/

/-- Local `p`-adic max identity for reduced rationals: `max(1, |q|_p) = pPartNat p q.den` (`q ≠ 0`). -/
theorem rat_padic_max_one_eq_pPartDen (p : PrimeNat) {q : Rat} (hq : q ≠ 0) :
    ratMax 1 (padicNormRat p q) = ((pPartNat p.1 q.den : Nat) : Rat) := by
  unfold padicNormRat
  simp only [hq, ↓reduceIte]
  by_cases hpd : p.1 ∣ q.den
  · have hnp_num : ¬ (p.1 ∣ q.num.natAbs) := by
      intro hpn
      have hgcd : p.1 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpn hpd
      rw [q.reduced] at hgcd
      have h1 : p.1 ≤ 1 := Nat.le_of_dvd (by decide) hgcd
      have h2 := p.2.1
      omega
    rw [pPartNat_of_not_dvd hnp_num]
    have hdiv1 : ((pPartNat p.1 q.den : Nat) : Rat) / ((1 : Nat) : Rat) =
        ((pPartNat p.1 q.den : Nat) : Rat) := by
      rw [Rat.div_def]
      grind
    rw [hdiv1]
    have hge1 : (1 : Rat) ≤ ((pPartNat p.1 q.den : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (pPartNat_pos p.1 q.den)
    unfold ratMax
    simp [hge1]
  · rw [pPartNat_of_not_dvd hpd]
    have hnum_ge1 : (1 : Rat) ≤ ((pPartNat p.1 q.num.natAbs : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (pPartNat_pos p.1 q.num.natAbs)
    have hnum_pos : (0 : Rat) < ((pPartNat p.1 q.num.natAbs : Nat) : Rat) := by grind
    have hle1 : ((1 : Nat) : Rat) / ((pPartNat p.1 q.num.natAbs : Nat) : Rat) ≤ 1 := by
      apply rat_div_le_of_le_mul hnum_pos
      grind
    unfold ratMax
    split
    · grind
    · rfl

/-- **Exact Closed-Form Weil Height on `ℚ`**:
For every `q : Rat`, `weilHeight ratPlaceSystem q = max(|q.num|, q.den)`. -/
theorem rat_weilHeight_eq_max (q : Rat) :
    weilHeight ratPlaceSystem q = ((Nat.max q.num.natAbs q.den : Nat) : Rat) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hnd_inf : ([RatPlace.inf] : List ratPlaceSystem.Place).Nodup :=
      List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    have h1 : weilHeight ratPlaceSystem 0 = projHeightOn ratPlaceSystem [RatPlace.inf] [1, 0] := by
      apply projHeightOn_congr_support ratPlaceSystem ⟨1, List.mem_cons_self, by decide⟩
        (ratPlaceSystem.supportOf_nodup _) hnd_inf
      · intro x hx hne v hv
        exact ratPlaceSystem.normAt_eq_one_of_not_mem_supportOf hx hne hv
      · intro x hx hne v _
        cases List.mem_cons.mp hx with
        | inl h =>
          subst h
          exact ratPlaceSystem.normAt_one v
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 => exact absurd h2 hne
          | inr h2 => cases h2
    rw [h1]
    unfold projHeightOn ratPlaceSystem
    simp only [List.map_cons, List.map_nil, listProd_cons, listProd_nil, ratPow, ratNormAt]
    have habs1 : ratAbs 1 = 1 := by unfold ratAbs; split <;> grind
    have habs0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [habs1, habs0, listMaxNonneg_pair_one (by decide)]
    have hmax10 : ratMax 1 0 = 1 := by unfold ratMax; split <;> grind
    rw [hmax10]
    have hnat : Nat.max (0 : Rat).num.natAbs (0 : Rat).den = 1 := rfl
    rw [hnat]
    grind
  · let P : List PrimeNat := dedupList (primeFactorsList q.num.natAbs ++ primeFactorsList q.den)
    let S : List RatPlace := RatPlace.inf :: P.map RatPlace.padic
    have hP_nd : P.Nodup := dedupList_nodup _
    have hS_nd : S.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
        cases heq
      · refine nodup_map_of_injective ?_ hP_nd
        intro a b hab
        cases hab
        rfl
    have hH_S : weilHeight ratPlaceSystem q = projHeightOn ratPlaceSystem S [1, q] := by
      apply projHeightOn_congr_support ratPlaceSystem ⟨1, List.mem_cons_self, by decide⟩
        (ratPlaceSystem.supportOf_nodup _) hS_nd
      · intro x hx hne v hv
        exact ratPlaceSystem.normAt_eq_one_of_not_mem_supportOf hx hne hv
      · intro x hx hne v hv
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact ratPlaceSystem.normAt_one v
        | inr h =>
          cases List.mem_cons.mp h with
          | inl h2 =>
            subst h2
            cases v with
            | inf =>
              exfalso
              exact hv List.mem_cons_self
            | padic p =>
              apply padicNormRat_eq_one_of_not_dvd p hne
              · intro hdn
                apply hv
                apply List.mem_cons_of_mem
                apply List.mem_map.mpr
                refine ⟨p, (mem_dedupList_iff _ p).mpr (List.mem_append_left _ ?_), rfl⟩
                exact mem_primeFactorsList_of_dvd (Int.natAbs_pos.mpr (rat_num_ne_zero hne)) p hdn
              · intro hdd
                apply hv
                apply List.mem_cons_of_mem
                apply List.mem_map.mpr
                refine ⟨p, (mem_dedupList_iff _ p).mpr (List.mem_append_right _ ?_), rfl⟩
                exact mem_primeFactorsList_of_dvd (Nat.pos_of_ne_zero x.den_nz) p hdd
          | inr h2 => cases h2
    rw [hH_S]
    unfold projHeightOn ratPlaceSystem
    simp only [S, List.map_cons, List.map_nil, List.map_map, listProd_cons, ratPow]
    have hpadic_map :
        P.map ((fun v => listMaxNonneg ([ratNormAt v 1, ratNormAt v q]) * 1) ∘ RatPlace.padic) =
        P.map (fun p => ((pPartNat p.1 q.den : Nat) : Rat)) := by
      refine List.map_congr_left ?_
      intro p _
      simp only [Function.comp_apply, ratNormAt, padicNormRat_one]
      rw [listMaxNonneg_pair_one (padicNormRat_nonneg p q), rat_padic_max_one_eq_pPartDen p hq0]
      grind
    rw [hpadic_map, ← natListProd_cast_rat P (fun p => pPartNat p.1 q.den)]
    have hden_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
    have hden_prod : natListProd (P.map (fun p => pPartNat p.1 q.den)) = q.den := by
      apply prod_pPartNat_eq_self hden_pos P hP_nd
      intro p hpd
      exact (mem_dedupList_iff _ p).mpr
        (List.mem_append_right _ (mem_primeFactorsList_of_dvd hden_pos p hpd))
    rw [hden_prod]
    simp only [ratNormAt]
    have habs1 : ratAbs 1 = 1 := by unfold ratAbs; split <;> grind
    rw [habs1, listMaxNonneg_pair_one (ratAbs_nonneg q), ratAbs_eq_natAbs_div_den q]
    have hden_rat_nn : (0 : Rat) ≤ ((q.den : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.zero_le q.den)
    have hden_rat_pos : (0 : Rat) < ((q.den : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr hden_pos
    have hden_rat_ne : ((q.den : Nat) : Rat) ≠ 0 := by grind
    have hmul_max : (ratMax 1 (((q.num.natAbs : Nat) : Rat) / ((q.den : Nat) : Rat)) * 1) *
        ((q.den : Nat) : Rat) =
        ratMax ((q.den : Nat) : Rat) ((q.num.natAbs : Nat) : Rat) := by
      have h1 : (ratMax 1 (((q.num.natAbs : Nat) : Rat) / ((q.den : Nat) : Rat)) * 1) *
          ((q.den : Nat) : Rat) =
          ((q.den : Nat) : Rat) *
            ratMax 1 (((q.num.natAbs : Nat) : Rat) / ((q.den : Nat) : Rat)) := by grind
      rw [h1, ← ratMax_mul_of_nonneg hden_rat_nn]
      have hl : ((q.den : Nat) : Rat) * 1 = ((q.den : Nat) : Rat) := by grind
      have hr : ((q.den : Nat) : Rat) *
          (((q.num.natAbs : Nat) : Rat) / ((q.den : Nat) : Rat)) =
          ((q.num.natAbs : Nat) : Rat) := by
        rw [Rat.div_def]
        have hinv : ((q.den : Nat) : Rat) * ((q.den : Nat) : Rat)⁻¹ = 1 :=
          Rat.mul_inv_cancel _ hden_rat_ne
        calc ((q.den : Nat) : Rat) * (((q.num.natAbs : Nat) : Rat) * ((q.den : Nat) : Rat)⁻¹)
            = (((q.den : Nat) : Rat) * ((q.den : Nat) : Rat)⁻¹) *
              ((q.num.natAbs : Nat) : Rat) := by grind
          _ = ((q.num.natAbs : Nat) : Rat) := by rw [hinv]; grind
      rw [hl, hr]
    rw [hmul_max]
    have hmax_bridge : ∀ a b : Nat,
        ratMax ((b : Nat) : Rat) ((a : Nat) : Rat) = ((Nat.max a b : Nat) : Rat) := by
      intro a b
      unfold ratMax
      have hdef : Nat.max a b = if a ≤ b then b else a := rfl
      rw [hdef]
      by_cases hba : b ≤ a
      · have hr : ((b : Nat) : Rat) ≤ ((a : Nat) : Rat) := Rat.natCast_le_natCast.mpr hba
        by_cases hab : a ≤ b
        · have heq : a = b := Nat.le_antisymm hab hba
          subst heq
          simp
        · simp [hr, hab]
      · have hab : a ≤ b := by omega
        have hnr : ¬ (((b : Nat) : Rat) ≤ ((a : Nat) : Rat)) :=
          fun hbad => hba (Rat.natCast_le_natCast.mp hbad)
        simp [hnr, hab]
    exact hmax_bridge q.num.natAbs q.den

/-- Integer interval `[-(B : Int), (B : Int)]` enumerated constructively. -/
def intRangeSym (B : Nat) : List Int :=
  (List.range (B + 1)).map (fun k : Nat => Int.ofNat k) ++
  (List.range B).map (fun k : Nat => -(Int.ofNat (k + 1)))

/-- Every integer `z` with `z.natAbs ≤ B` belongs to `intRangeSym B`. -/
theorem mem_intRangeSym_of_natAbs_le {B : Nat} {z : Int} (hz : z.natAbs ≤ B) :
    z ∈ intRangeSym B := by
  unfold intRangeSym
  cases z with
  | ofNat k =>
    apply List.mem_append_left
    apply List.mem_map.mpr
    have hzk : (Int.ofNat k).natAbs = k := rfl
    rw [hzk] at hz
    exact ⟨k, List.mem_range.mpr (by omega), rfl⟩
  | negSucc k =>
    apply List.mem_append_right
    apply List.mem_map.mpr
    have hzk : (Int.negSucc k).natAbs = k + 1 := rfl
    rw [hzk] at hz
    exact ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-- Explicit finite Northcott box enumerating all `q ∈ ℚ` with `weilHeight ratPlaceSystem q ≤ B`. -/
def ratNorthcottBox (B : Nat) : List Rat :=
  ((List.range B).map (fun d : Nat => d + 1)).flatMap (fun den : Nat =>
    (intRangeSym B).map (fun num : Int => (num : Rat) / ((den : Nat) : Rat)))

/-- **Constructive Northcott Finiteness Theorem on `ℚ`**:
For every bound `B : Nat`, the explicit finite list `ratNorthcottBox B` contains every
`q : Rat` satisfying `weilHeight ratPlaceSystem q ≤ (B : Rat)`. -/
theorem rat_northcott_complete (B : Nat) (q : Rat)
    (hB : weilHeight ratPlaceSystem q ≤ ((B : Nat) : Rat)) :
    q ∈ ratNorthcottBox B := by
  rw [rat_weilHeight_eq_max q] at hB
  have hmax_le : Nat.max q.num.natAbs q.den ≤ B := Rat.natCast_le_natCast.mp hB
  have h1 : q.num.natAbs ≤ Nat.max q.num.natAbs q.den := Nat.le_max_left _ _
  have h2 : q.den ≤ Nat.max q.num.natAbs q.den := Nat.le_max_right _ _
  have hnum_le : q.num.natAbs ≤ B := Nat.le_trans h1 hmax_le
  have hden_le : q.den ≤ B := Nat.le_trans h2 hmax_le
  have hden_pos : 1 ≤ q.den := Nat.pos_of_ne_zero q.den_nz
  unfold ratNorthcottBox
  apply List.mem_flatMap.mpr
  refine ⟨q.den, ?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨q.den - 1, List.mem_range.mpr (by omega), by omega⟩
  · apply List.mem_map.mpr
    refine ⟨q.num, mem_intRangeSym_of_natAbs_le hnum_le, (rat_eq_num_div_den q).symm⟩

/-- Evaluation of an integer polynomial `P(X) = c_0 + c_1 X + ... + c_d X^d`. -/
def evalIntPoly : List Int → Rat → Rat
  | [], _ => 0
  | c :: cs, x => (c : Rat) + x * evalIntPoly cs x

/-- Formal degree `max(cs.length - 1, 0)` of a coefficient list `cs : List Int`. -/
def polyDeg : List Int → Nat
  | [] => 0
  | [_] => 0
  | _ :: c₁ :: rest => (c₁ :: rest).length

/-- Exact cleared-denominator integer polynomial `b^(polyDeg cs) * P(a / b) ∈ ℤ`. -/
def clearedIntPoly : List Int → Int → Nat → Int
  | [], _, _ => 0
  | [c], _, _ => c
  | c :: c₁ :: rest, a, b =>
    c * ((b : Int) ^ (c₁ :: rest).length) + a * clearedIntPoly (c₁ :: rest) a b

/-- Exact identity `(b : Rat)^(polyDeg cs) * evalIntPoly cs (a / b) = (clearedIntPoly cs a b : Rat)`. -/
theorem clearedIntPoly_eq :
    ∀ (cs : List Int) (a : Int) {b : Nat}, b ≠ 0 →
      ratPow ((b : Nat) : Rat) (polyDeg cs) *
        evalIntPoly cs ((a : Rat) / ((b : Nat) : Rat)) =
      (clearedIntPoly cs a b : Rat)
  | [], _, _, _ => by
    simp only [polyDeg, ratPow_zero, evalIntPoly, clearedIntPoly]
    grind
  | [c], a, b, _ => by
    simp only [polyDeg, ratPow_zero, evalIntPoly, clearedIntPoly]
    grind
  | c :: c₁ :: rest, a, b, hb => by
    have hb_pos : (0 : Rat) < ((b : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero hb)
    have hb_ne : ((b : Nat) : Rat) ≠ 0 := by grind
    have hdeg_tail : polyDeg (c₁ :: rest) + 1 = (c₁ :: rest).length := by
      cases rest <;> rfl
    have hdeg_head : polyDeg (c :: c₁ :: rest) = polyDeg (c₁ :: rest) + 1 := by
      unfold polyDeg
      exact hdeg_tail.symm
    rw [hdeg_head]
    have hcomm : polyDeg (c₁ :: rest) + 1 = 1 + polyDeg (c₁ :: rest) := Nat.add_comm _ _
    rw [hcomm, ratPow_add, ratPow_succ, ratPow_zero]
    have ih := clearedIntPoly_eq (c₁ :: rest) a hb
    have hpow_cast : (((b : Int) ^ (c₁ :: rest).length : Int) : Rat) =
        ((b : Nat) : Rat) * ratPow ((b : Nat) : Rat) (polyDeg (c₁ :: rest)) := by
      rw [← hdeg_tail]
      have haux : ∀ m : Nat, (((b : Int) ^ m : Int) : Rat) = ratPow ((b : Nat) : Rat) m := by
        intro m
        induction m with
        | zero => rfl
        | succ k ihk =>
          rw [Int.pow_succ, Rat.intCast_mul, ihk, ratPow_succ]
          grind
      rw [Int.pow_succ, Rat.intCast_mul, haux]
      grind
    have heval : evalIntPoly (c :: c₁ :: rest) ((a : Rat) / ((b : Nat) : Rat)) =
        (c : Rat) + ((a : Rat) / ((b : Nat) : Rat)) *
          evalIntPoly (c₁ :: rest) ((a : Rat) / ((b : Nat) : Rat)) := rfl
    have hclear : clearedIntPoly (c :: c₁ :: rest) a b =
        c * ((b : Int) ^ (c₁ :: rest).length) + a * clearedIntPoly (c₁ :: rest) a b := rfl
    rw [heval, hclear, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, hpow_cast, ← ih]
    rw [Rat.div_def]
    have hinv : ((b : Nat) : Rat) * ((b : Nat) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hb_ne
    let R := ratPow ((b : Nat) : Rat) (polyDeg (c₁ :: rest))
    let E := evalIntPoly (c₁ :: rest) ((a : Rat) * ((b : Nat) : Rat)⁻¹)
    change (((b : Nat) : Rat) * 1 * R) * ((c : Rat) + ((a : Rat) * ((b : Nat) : Rat)⁻¹) * E) =
      (c : Rat) * (((b : Nat) : Rat) * R) + (a : Rat) * (R * E)
    calc (((b : Nat) : Rat) * 1 * R) * ((c : Rat) + ((a : Rat) * ((b : Nat) : Rat)⁻¹) * E)
        = (c : Rat) * (((b : Nat) : Rat) * R) +
          (a : Rat) * (((b : Nat) : Rat) * ((b : Nat) : Rat)⁻¹) * (R * E) := by grind
      _ = (c : Rat) * (((b : Nat) : Rat) * R) + (a : Rat) * (R * E) := by rw [hinv]; grind

/-- **Sharp Liouville Polynomial Root Lower Bound on `ℚ`**:
For any integer polynomial `cs : List Int` of formal degree `d = polyDeg cs` and any `q : Rat`,
if `evalIntPoly cs q ≠ 0`, then `(1 : Rat) / (q.den)^d ≤ |evalIntPoly cs q|`. -/
theorem liouville_int_poly_lower_bound (cs : List Int) (q : Rat)
    (hne : evalIntPoly cs q ≠ 0) :
    (1 : Rat) / ratPow ((q.den : Nat) : Rat) (polyDeg cs) ≤ ratAbs (evalIntPoly cs q) := by
  have hrep := rat_eq_num_div_den q
  have hclear := clearedIntPoly_eq cs q.num q.den_nz
  rw [← hrep] at hclear
  have hden_pos : (0 : Rat) < ((q.den : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hpow_pos : (0 : Rat) < ratPow ((q.den : Nat) : Rat) (polyDeg cs) :=
    ratPow_pos hden_pos (polyDeg cs)
  have hpow_nn : (0 : Rat) ≤ ratPow ((q.den : Nat) : Rat) (polyDeg cs) := by grind
  let Z : Int := clearedIntPoly cs q.num q.den
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hzero : ratPow ((q.den : Nat) : Rat) (polyDeg cs) * evalIntPoly cs q = 0 := by
      rw [hclear]
      change (Z : Rat) = 0
      rw [h0]
      rfl
    have hpos_abs : (0 : Rat) < ratAbs (evalIntPoly cs q) := ratAbs_pos_of_ne_zero hne
    have hprod_pos : (0 : Rat) <
        ratPow ((q.den : Nat) : Rat) (polyDeg cs) * ratAbs (evalIntPoly cs q) :=
      rat_mul_pos hpow_pos hpos_abs
    have habs_zero : ratAbs (ratPow ((q.den : Nat) : Rat) (polyDeg cs) * evalIntPoly cs q) = 0 := by
      rw [hzero]
      unfold ratAbs
      split <;> grind
    rw [ratAbs_mul, ratAbs_of_nonneg hpow_nn] at habs_zero
    grind
  have hZ_ge1 : (1 : Rat) ≤ ratAbs (Z : Rat) := by
    cases hZ : Z with
    | ofNat k =>
      have hk_pos : 1 ≤ k := by
        cases k with
        | zero => exact absurd hZ hZ_ne
        | succ m => omega
      have hnn : (0 : Rat) ≤ (Int.ofNat k : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.zero_le k)
      rw [ratAbs_of_nonneg hnn]
      exact Rat.natCast_le_natCast.mpr hk_pos
    | negSucc k =>
      have hneg : (Int.negSucc k : Rat) < 0 := by
        change -(((k + 1 : Nat) : Rat)) < 0
        have hp : (0 : Rat) < ((k + 1 : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (Nat.succ_pos k)
        grind
      rw [ratAbs_of_neg hneg]
      have hval : -((Int.negSucc k : Int) : Rat) = ((k + 1 : Nat) : Rat) := by
        change -(-(((k + 1 : Nat) : Rat))) = _
        grind
      rw [hval]
      exact Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le k))
  have habs_prod : ratAbs (Z : Rat) =
      ratPow ((q.den : Nat) : Rat) (polyDeg cs) * ratAbs (evalIntPoly cs q) := by
    change ratAbs (clearedIntPoly cs q.num q.den : Rat) = _
    rw [← hclear, ratAbs_mul, ratAbs_of_nonneg hpow_nn]
  rw [habs_prod] at hZ_ge1
  apply rat_div_le_of_le_mul hpow_pos
  grind

/-! ### 3. Paranoid Controls: Concrete Height & Sharpness of Archimedean Factor `2` -/

/-- Reduced rational witness `-12 / 35`. -/
def ratMinus12Div35 : Rat :=
  { num := -12, den := 35, den_nz := by decide, reduced := by decide }

/-- Reduced rational witness `-1 / 2`. -/
def ratMinusHalf : Rat :=
  { num := -1, den := 2, den_nz := by decide, reduced := by decide }

/-- **Positive Non-Vacuity Control 1**: `weilHeight ratPlaceSystem (-12 / 35) = 35`, and
`-1 / 2 ∈ ratNorthcottBox 2`. -/
theorem control_weil_height_and_northcott :
    ratMinus12Div35 = (-12 : Rat) / (35 : Rat) ∧
    weilHeight ratPlaceSystem ratMinus12Div35 = 35 ∧
    ratMinusHalf ∈ ratNorthcottBox 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := rat_eq_num_div_den ratMinus12Div35
    simpa [ratMinus12Div35] using h
  · rw [rat_weilHeight_eq_max]
    rfl
  · apply rat_northcott_complete 2 ratMinusHalf
    rw [rat_weilHeight_eq_max]
    have hm : Nat.max ratMinusHalf.num.natAbs ratMinusHalf.den = 2 := rfl
    rw [hm]
    exact Rat.le_refl

/-- **Sharpness / Negative Control 2 (`user:math-conjecture-audit` Witness)**:
At the purely ultrametric `2`-adic place `v = RatPlace.padic prime2`, taking `α = 1` and `β = -1`
gives `H(1) = 1`, `H(-1) = 1`, and `|1 + (-(-1))|_2 = |2|_2 = 1 / 2`.
Dropping `globalArchFactor ratPlaceSystem = 2` from `liouville_diff_lower_bound` yields the
corrupted claim `1 / (H(1) * H(-1)) ≤ |1 - (-1)|_2` (`1 ≤ 1 / 2`), which is **FALSE**! -/
theorem control_liouville_arch_factor_two_sharp :
    weilHeight ratPlaceSystem 1 = 1 ∧
    weilHeight ratPlaceSystem (-1) = 1 ∧
    ratPlaceSystem.normAt (RatPlace.padic prime2) ((1 : Rat) + (-(-1 : Rat))) = (1 : Rat) / (2 : Rat) ∧
    ¬ ((1 : Rat) / (weilHeight ratPlaceSystem 1 * weilHeight ratPlaceSystem (-1)) ≤
        ratPlaceSystem.normAt (RatPlace.padic prime2) ((1 : Rat) + (-(-1 : Rat)))) := by
  have hH1 : weilHeight ratPlaceSystem 1 = 1 := by
    rw [rat_weilHeight_eq_max]
    rfl
  have hHm1 : weilHeight ratPlaceSystem (-1) = 1 := by
    rw [weilHeight_neg ratPlaceSystem (by decide) 1]
    exact hH1
  have hsum : (1 : Rat) + (-(-1 : Rat)) = ((2 : Int) : Rat) / ((1 : Nat) : Rat) := by grind
  have hnorm : ratPlaceSystem.normAt (RatPlace.padic prime2) ((1 : Rat) + (-(-1 : Rat))) =
      (1 : Rat) / (2 : Rat) := by
    change padicNormRat prime2 ((1 : Rat) + (-(-1 : Rat))) = (1 : Rat) / (2 : Rat)
    rw [hsum, padicNormRat_divInt prime2 (a := 2) (b := 1) (by decide) (by decide)]
    have hp1 : pPartNat prime2.1 1 = 1 := rfl
    have hp2 : pPartNat prime2.1 (2 : Int).natAbs = 2 := rfl
    rw [hp1, hp2]
    rfl
  refine ⟨hH1, hHm1, hnorm, ?_⟩
  rw [hH1, hHm1, hnorm]
  grind

end DiophantineParanoid.Core
