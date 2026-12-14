/-!
# Tier-0 Exact Rational Algebra & Finite Operators (`DiophantineParanoid.Core.RatAlgebra`)

Self-contained, constructive rational arithmetic infrastructure over Lean 4's core `Rat` type,
providing finite sums, finite products, coordinate maxima, natural powers, absolute values,
and exact ordered-field inequalities with zero external dependencies.
-/

namespace DiophantineParanoid.Core

/-- Square of any rational number is non-negative. -/
theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have hneg : (0 : Rat) ≤ -x := by grind
    have hmul : (-x) * (-x) = x * x := by grind
    rw [← hmul]
    exact Rat.mul_nonneg hneg hneg

/-- Strict positivity of a product of two strictly positive rationals. -/
theorem rat_mul_pos {x y : Rat} (hx : (0 : Rat) < x) (hy : (0 : Rat) < y) :
    (0 : Rat) < x * y := by
  have hnn : (0 : Rat) ≤ x * y := Rat.mul_nonneg (by grind) (by grind)
  have hne : x * y ≠ 0 := by
    intro hzero
    have hx_ne : x ≠ 0 := by grind
    have hinv : (x⁻¹ * x) * y = x⁻¹ * 0 := by rw [Rat.mul_assoc, hzero]
    have hx_inv : x⁻¹ * x = 1 := by
      rw [Rat.mul_comm]
      exact Rat.mul_inv_cancel x hx_ne
    rw [hx_inv] at hinv
    grind
  grind

/-- Strict positivity of a square of a nonzero rational. -/
theorem rat_sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : (0 : Rat) < x * x := by
  by_cases hpos : (0 : Rat) < x
  · exact rat_mul_pos hpos hpos
  · have hneg : (0 : Rat) < -x := by grind
    have hmul : (-x) * (-x) = x * x := by grind
    rw [← hmul]
    exact rat_mul_pos hneg hneg

/-- Left cancellation of a strictly positive multiplier across `≤`. -/
theorem rat_le_of_mul_le_mul_left {a x y : Rat} (ha : (0 : Rat) < a) (h : a * x ≤ a * y) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : (0 : Rat) < x - y := by grind
    have hprod : (0 : Rat) < a * (x - y) := rat_mul_pos ha hlt
    grind

/-- Monotonicity of multiplication on the right by a non-negative rational. -/
theorem rat_mul_le_mul_of_nonneg_right {x y c : Rat} (hxy : x ≤ y) (hc : (0 : Rat) ≤ c) :
    x * c ≤ y * c := by
  have hleft : c * x ≤ c * y := Rat.mul_le_mul_of_nonneg_left hxy hc
  grind

/-- Product inequality `a * c ≤ b * d` for non-negative terms. -/
theorem rat_mul_le_mul {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : (0 : Rat) ≤ a) (hd : (0 : Rat) ≤ d) :
    a * c ≤ b * d := by
  have h3 : a * c ≤ a * d := Rat.mul_le_mul_of_nonneg_left hcd ha
  have h2 : a * d ≤ b * d := rat_mul_le_mul_of_nonneg_right hab hd
  grind

/-- Inverse of a strictly positive rational is strictly positive. -/
theorem rat_inv_pos {b : Rat} (hb : (0 : Rat) < b) : (0 : Rat) < b⁻¹ := by
  have hb_ne : b ≠ 0 := by grind
  have hprod : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb_ne
  by_cases hpos : (0 : Rat) < b⁻¹
  · exact hpos
  · have hle : b⁻¹ ≤ 0 := by grind
    have hmul : b * b⁻¹ ≤ b * 0 := Rat.mul_le_mul_of_nonneg_left hle (by grind)
    rw [hprod] at hmul
    grind

/-- Division upper bound `a / b ≤ c` from `a ≤ c * b` for `0 < b`. -/
theorem rat_div_le_of_le_mul {a b c : Rat} (hb : (0 : Rat) < b) (h : a ≤ c * b) :
    a / b ≤ c := by
  have hinv_pos : (0 : Rat) < b⁻¹ := rat_inv_pos hb
  have hb_ne : b ≠ 0 := by grind
  have hmul : a * b⁻¹ ≤ (c * b) * b⁻¹ :=
    rat_mul_le_mul_of_nonneg_right h (by grind)
  have hrhs : (c * b) * b⁻¹ = c := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb_ne]
    grind
  rw [Rat.div_def]
  grind

/-- Division lower bound `c ≤ a / b` from `c * b ≤ a` for `0 < b`. -/
theorem rat_le_div_of_mul_le {a b c : Rat} (hb : (0 : Rat) < b) (h : c * b ≤ a) :
    c ≤ a / b := by
  have hinv_pos : (0 : Rat) < b⁻¹ := rat_inv_pos hb
  have hb_ne : b ≠ 0 := by grind
  have hmul : (c * b) * b⁻¹ ≤ a * b⁻¹ :=
    rat_mul_le_mul_of_nonneg_right h (by grind)
  have hlhs : (c * b) * b⁻¹ = c := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb_ne]
    grind
  rw [Rat.div_def]
  grind

/-- Rational absolute value `|x|`. -/
def ratAbs (x : Rat) : Rat :=
  if (0 : Rat) ≤ x then x else -x

/-- Rational absolute value is always non-negative. -/
theorem ratAbs_nonneg (x : Rat) : (0 : Rat) ≤ ratAbs x := by
  unfold ratAbs
  split <;> grind

/-- Simplification of `ratAbs` for non-negative inputs. -/
theorem ratAbs_of_nonneg {x : Rat} (hx : (0 : Rat) ≤ x) : ratAbs x = x := by
  unfold ratAbs
  split <;> grind

/-- Simplification of `ratAbs` for negative inputs. -/
theorem ratAbs_of_neg {x : Rat} (hx : x < 0) : ratAbs x = -x := by
  unfold ratAbs
  split <;> grind

/-- Negation invariance `|-x| = |x|`. -/
theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by
  unfold ratAbs
  split <;> split <;> grind

/-- Strict positivity of `|x|` for `x ≠ 0`. -/
theorem ratAbs_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : (0 : Rat) < ratAbs x := by
  unfold ratAbs
  split <;> grind

/-- Zero characterization `|x| = 0 ↔ x = 0`. -/
theorem ratAbs_eq_zero_iff (x : Rat) : ratAbs x = 0 ↔ x = 0 := by
  unfold ratAbs
  split <;> grind

/-- Multiplicativity of absolute value `|x * y| = |x| * |y|`. -/
theorem ratAbs_mul (x y : Rat) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  by_cases hx : (0 : Rat) ≤ x
  · by_cases hy : (0 : Rat) ≤ y
    · have hxy : (0 : Rat) ≤ x * y := Rat.mul_nonneg hx hy
      rw [ratAbs_of_nonneg hx, ratAbs_of_nonneg hy, ratAbs_of_nonneg hxy]
    · have hy_neg : y < 0 := by grind
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : (0 : Rat) * y = 0 := by grind
        have hr0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [h0, hr0]
        grind
      · have hx_pos : (0 : Rat) < x := by grind
        have hxy_neg : x * y < 0 := by
          have hp : (0 : Rat) < x * (-y) := rat_mul_pos hx_pos (by grind)
          grind
        rw [ratAbs_of_nonneg hx, ratAbs_of_neg hy_neg, ratAbs_of_neg hxy_neg]
        grind
  · have hx_neg : x < 0 := by grind
    by_cases hy : (0 : Rat) ≤ y
    · by_cases hy0 : y = 0
      · subst hy0
        have hmul0 : x * 0 = 0 := by grind
        have hr0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [hmul0, hr0]
        grind
      · have hy_pos : (0 : Rat) < y := by grind
        have hxy_neg : x * y < 0 := by
          have hp : (0 : Rat) < (-x) * y := rat_mul_pos (by grind) hy_pos
          grind
        rw [ratAbs_of_neg hx_neg, ratAbs_of_nonneg hy, ratAbs_of_neg hxy_neg]
        grind
    · have hy_neg : y < 0 := by grind
      have hp : (0 : Rat) < (-x) * (-y) := rat_mul_pos (by grind) (by grind)
      have hxy_pos : (0 : Rat) ≤ x * y := by grind
      rw [ratAbs_of_neg hx_neg, ratAbs_of_neg hy_neg, ratAbs_of_nonneg hxy_pos]
      grind

/-- Archimedean triangle inequality `|x + y| ≤ |x| + |y|`. -/
theorem ratAbs_add (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs
  split <;> split <;> split <;> grind

/-- Maximum of two rational numbers. -/
def ratMax (x y : Rat) : Rat :=
  if x ≤ y then y else x

/-- Left argument is bounded by `ratMax`. -/
theorem le_ratMax_left (x y : Rat) : x ≤ ratMax x y := by
  unfold ratMax
  split <;> grind

/-- Right argument is bounded by `ratMax`. -/
theorem le_ratMax_right (x y : Rat) : y ≤ ratMax x y := by
  unfold ratMax
  split <;> grind

/-- Least upper bound property of `ratMax`. -/
theorem ratMax_le {x y z : Rat} (hx : x ≤ z) (hy : y ≤ z) : ratMax x y ≤ z := by
  unfold ratMax
  split <;> grind

/-- Homogeneity of `ratMax` under scaling by `0 ≤ c`. -/
theorem ratMax_mul_of_nonneg {c : Rat} (hc : (0 : Rat) ≤ c) (x y : Rat) :
    ratMax (c * x) (c * y) = c * ratMax x y := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : ∀ z : Rat, (0 : Rat) * z = 0 := by intro z; grind
    unfold ratMax
    rw [h0 x, h0 y, h0]
    split <;> grind
  · have hc_pos : (0 : Rat) < c := by grind
    unfold ratMax
    by_cases hxy : x ≤ y
    · have hmul : c * x ≤ c * y := Rat.mul_le_mul_of_nonneg_left hxy hc
      simp [hxy, hmul]
    · have hnot : ¬ (c * x ≤ c * y) := by
        intro hbad
        exact hxy (rat_le_of_mul_le_mul_left hc_pos hbad)
      simp [hxy, hnot]

/-- Natural-number power `ratPow x n = x^n` on `Rat`. -/
def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * ratPow x n

/-- `x^0 = 1`. -/
@[simp] theorem ratPow_zero (x : Rat) : ratPow x 0 = 1 := rfl

/-- `x^(n+1) = x * x^n`. -/
@[simp] theorem ratPow_succ (x : Rat) (n : Nat) : ratPow x (n + 1) = x * ratPow x n := rfl

/-- `1^n = 1`. -/
theorem ratPow_one_base (n : Nat) : ratPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ratPow_succ, ih]
    grind

/-- Non-negativity of `x^n` for `0 ≤ x`. -/
theorem ratPow_nonneg {x : Rat} (hx : (0 : Rat) ≤ x) (n : Nat) : (0 : Rat) ≤ ratPow x n := by
  induction n with
  | zero =>
    rw [ratPow_zero]
    decide
  | succ k ih =>
    rw [ratPow_succ]
    exact Rat.mul_nonneg hx ih

/-- Strict positivity of `x^n` for `0 < x`. -/
theorem ratPow_pos {x : Rat} (hx : (0 : Rat) < x) (n : Nat) : (0 : Rat) < ratPow x n := by
  induction n with
  | zero =>
    rw [ratPow_zero]
    decide
  | succ k ih =>
    rw [ratPow_succ]
    exact rat_mul_pos hx ih

/-- Multiplicativity `(x * y)^n = x^n * y^n`. -/
theorem ratPow_mul_distrib (x y : Rat) (n : Nat) :
    ratPow (x * y) n = ratPow x n * ratPow y n := by
  induction n with
  | zero =>
    simp only [ratPow_zero]
    grind
  | succ k ih =>
    simp only [ratPow_succ, ih]
    grind

/-- Monotonicity `x^n ≤ y^n` for `0 ≤ x ≤ y`. -/
theorem ratPow_mono {x y : Rat} (hx : (0 : Rat) ≤ x) (hxy : x ≤ y) (n : Nat) :
    ratPow x n ≤ ratPow y n := by
  induction n with
  | zero =>
    simp only [ratPow_zero]
    decide
  | succ k ih =>
    simp only [ratPow_succ]
    exact rat_mul_le_mul hxy ih hx (ratPow_nonneg (by grind) k)

/-- Addition of exponents `x^(m + n) = x^m * x^n`. -/
theorem ratPow_add (x : Rat) (m n : Nat) :
    ratPow x (m + n) = ratPow x m * ratPow x n := by
  induction m with
  | zero =>
    have h0 : 0 + n = n := Nat.zero_add n
    rw [h0, ratPow_zero]
    grind
  | succ k ih =>
    have hs : (k + 1) + n = (k + n) + 1 := Nat.succ_add k n
    rw [hs, ratPow_succ, ratPow_succ, ih]
    grind

/-- Finite sum `∑_{i=0}^{n-1} f(i)` over `Rat`. -/
def finSum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Empty sum is `0`. -/
@[simp] theorem finSum_zero (f : Nat → Rat) : finSum 0 f = 0 := rfl

/-- Successor step for `finSum`. -/
@[simp] theorem finSum_succ (n : Nat) (f : Nat → Rat) :
    finSum (n + 1) f = finSum n f + f n := rfl

/-- Congruence of `finSum` when summands agree on `i < n`. -/
theorem finSum_congr (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Sum of zeros is `0`. -/
theorem finSum_const_zero (n : Nat) : finSum n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, ih]
    grind

/-- Non-negativity of `finSum` for non-negative summands. -/
theorem finSum_nonneg (n : Nat) {f : Nat → Rat} (hf : ∀ i, i < n → (0 : Rat) ≤ f i) :
    (0 : Rat) ≤ finSum n f := by
  induction n with
  | zero =>
    rw [finSum_zero]
    decide
  | succ k ih =>
    have hprev : (0 : Rat) ≤ finSum k f := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hlast : (0 : Rat) ≤ f k := hf k (Nat.lt_succ_self k)
    simp only [finSum_succ]
    grind

/-- Additivity `∑ (f + g) = ∑ f + ∑ g`. -/
theorem finSum_add (n : Nat) (f g : Nat → Rat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    grind
  | succ k ih =>
    simp only [finSum_succ, ih]
    grind

/-- Left scalar distributivity `∑ (c * f_i) = c * ∑ f_i`. -/
theorem finSum_const_mul (n : Nat) (c : Rat) (f : Nat → Rat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    grind
  | succ k ih =>
    simp only [finSum_succ, ih]
    grind

/-- Right scalar distributivity `∑ (f_i * c) = (∑ f_i) * c`. -/
theorem finSum_mul_const (n : Nat) (f : Nat → Rat) (c : Rat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    grind
  | succ k ih =>
    simp only [finSum_succ, ih]
    grind

/-- Discrete Fubini swap of finite double sums `∑_{i < m} ∑_{j < n} = ∑_{j < n} ∑_{i < m}`. -/
theorem finSum_comm (m n : Nat) (f : Nat → Nat → Rat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero]
    exact (finSum_const_zero n).symm
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih, ← finSum_add]

/-- Termwise monotonicity of `finSum`. -/
theorem finSum_mono (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    decide
  | succ k ih =>
    have hprev : finSum k f ≤ finSum k g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast : f k ≤ g k := h k (Nat.lt_succ_self k)
    simp only [finSum_succ]
    grind

/-- Constant sum `∑_{i=0}^{n-1} c = (n : Rat) * c`. -/
theorem finSum_const (n : Nat) (c : Rat) :
    finSum n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero =>
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [finSum_zero, h0]
    grind
  | succ k ih =>
    simp only [finSum_succ, ih]
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
      exact Rat.natCast_add k 1
    rw [hcast]
    grind

/-- Product of a list of rationals. -/
def listProd : List Rat → Rat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Product of empty list is `1`. -/
@[simp] theorem listProd_nil : listProd [] = 1 := rfl

/-- Product of cons cell. -/
@[simp] theorem listProd_cons (x : Rat) (xs : List Rat) :
    listProd (x :: xs) = x * listProd xs := rfl

/-- Non-negativity of `listProd` for non-negative elements. -/
theorem listProd_nonneg {xs : List Rat} (h : ∀ x ∈ xs, (0 : Rat) ≤ x) :
    (0 : Rat) ≤ listProd xs := by
  induction xs with
  | nil =>
    rw [listProd_nil]
    decide
  | cons x rest ih =>
    simp only [listProd_cons]
    exact Rat.mul_nonneg (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Strict positivity of `listProd` for strictly positive elements. -/
theorem listProd_pos {xs : List Rat} (h : ∀ x ∈ xs, (0 : Rat) < x) :
    (0 : Rat) < listProd xs := by
  induction xs with
  | nil =>
    rw [listProd_nil]
    decide
  | cons x rest ih =>
    simp only [listProd_cons]
    exact rat_mul_pos (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Pointwise product of two mapped lists. -/
theorem listProd_map_mul {α : Type} (xs : List α) (f g : α → Rat) :
    listProd (xs.map (fun a => f a * g a)) =
      listProd (xs.map f) * listProd (xs.map g) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listProd_nil]
    grind
  | cons a rest ih =>
    simp only [List.map_cons, listProd_cons, ih]
    grind

/-- Pointwise monotonicity of `listProd` over mapped lists with non-negative terms. -/
theorem listProd_map_mono {α : Type} (xs : List α) (f g : α → Rat)
    (hf : ∀ a ∈ xs, (0 : Rat) ≤ f a)
    (hfg : ∀ a ∈ xs, f a ≤ g a) :
    listProd (xs.map f) ≤ listProd (xs.map g) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listProd_nil]
    decide
  | cons a rest ih =>
    simp only [List.map_cons, listProd_cons]
    have hfa : (0 : Rat) ≤ f a := hf a List.mem_cons_self
    have hfga : f a ≤ g a := hfg a List.mem_cons_self
    have hrest_le : listProd (rest.map f) ≤ listProd (rest.map g) :=
      ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
         (fun b hb => hfg b (List.mem_cons_of_mem a hb))
    have hrest_g_nn : (0 : Rat) ≤ listProd (rest.map g) := by
      refine listProd_nonneg ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hfb : (0 : Rat) ≤ f b := hf b (List.mem_cons_of_mem a hb)
      have hfgb : f b ≤ g b := hfg b (List.mem_cons_of_mem a hb)
      grind
    exact rat_mul_le_mul hfga hrest_le hfa hrest_g_nn

/-- Map of constant `1` evaluates to `listProd = 1`. -/
theorem listProd_map_one {α : Type} (xs : List α) :
    listProd (xs.map (fun _ => (1 : Rat))) = 1 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.map_cons, listProd_cons, ih]
    grind

/-- Non-negative maximum of a list of non-negative rationals (`0` on `[]`). -/
def listMaxNonneg : List Rat → Rat
  | [] => 0
  | x :: xs => ratMax x (listMaxNonneg xs)

/-- `listMaxNonneg` is always non-negative when all entries are non-negative. -/
theorem listMaxNonneg_nonneg {xs : List Rat} (h : ∀ x ∈ xs, (0 : Rat) ≤ x) :
    (0 : Rat) ≤ listMaxNonneg xs := by
  induction xs with
  | nil =>
    change (0 : Rat) ≤ 0
    decide
  | cons x rest _ =>
    unfold listMaxNonneg
    have hx : (0 : Rat) ≤ x := h x List.mem_cons_self
    have hle : x ≤ ratMax x (listMaxNonneg rest) := le_ratMax_left x (listMaxNonneg rest)
    grind

/-- Every member of `xs` is bounded above by `listMaxNonneg xs`. -/
theorem mem_le_listMaxNonneg {xs : List Rat} {x : Rat} (hx : x ∈ xs) :
    x ≤ listMaxNonneg xs := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    unfold listMaxNonneg
    cases List.mem_cons.mp hx with
    | inl hxy =>
      subst hxy
      exact le_ratMax_left x (listMaxNonneg rest)
    | inr hrest =>
      have h1 : x ≤ listMaxNonneg rest := ih hrest
      have h2 : listMaxNonneg rest ≤ ratMax y (listMaxNonneg rest) :=
        le_ratMax_right y (listMaxNonneg rest)
      grind

/-- Upper bound criterion for `listMaxNonneg`. -/
theorem listMaxNonneg_le {xs : List Rat} {B : Rat} (hB : (0 : Rat) ≤ B)
    (h : ∀ x ∈ xs, x ≤ B) : listMaxNonneg xs ≤ B := by
  induction xs with
  | nil => exact hB
  | cons y rest ih =>
    unfold listMaxNonneg
    exact ratMax_le (h y List.mem_cons_self)
      (ih (fun z hz => h z (List.mem_cons_of_mem y hz)))

/-- Positive scalar homogeneity of `listMaxNonneg` under `0 ≤ c`. -/
theorem listMaxNonneg_map_mul {α : Type} (xs : List α) {c : Rat} (hc : (0 : Rat) ≤ c)
    (f : α → Rat) :
    listMaxNonneg (xs.map (fun a => c * f a)) = c * listMaxNonneg (xs.map f) := by
  induction xs with
  | nil =>
    change (0 : Rat) = c * 0
    grind
  | cons a rest ih =>
    simp only [List.map_cons, listMaxNonneg]
    rw [ih, ratMax_mul_of_nonneg hc]

end DiophantineParanoid.Core
