-- Erdos 1070 Part (ii): Zero-Mathlib (Init-Only) Formal Verification Core
-- Target: Erdos1070.erdos_1070.parts.ii
-- Toolchain: Lean 4.36.0 (Init-only, 0 sorry, 0 admit, 0 axiom, 0 native_decide)

section InitCompat

private theorem Nat.le.trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2
private theorem Nat.le.trans_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c := Nat.lt_of_le_of_lt h1 h2
private theorem Nat.lt.trans_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c := Nat.lt_of_lt_of_le h1 h2
private theorem Nat.lt.trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c := Nat.lt_trans h1 h2
private theorem Nat.lt.trans_eq {a b c : Nat} (h1 : a < b) (h2 : b = c) : a < c := h2 ▸ h1

private def bitCons (b : Bool) (n : Nat) : Nat :=
  2 * n + (if b then 1 else 0)

private theorem bitCons_lt {b : Bool} {n m : Nat} (h : n < m) : bitCons b n < 2 * m := by
  unfold bitCons
  cases b <;> simp <;> omega

private theorem testBit_bitCons_zero (b : Bool) (n : Nat) : (bitCons b n).testBit 0 = b := by
  unfold bitCons
  rw [Nat.testBit_zero]
  cases b <;> simp <;> omega

private theorem testBit_bitCons_succ (b : Bool) (n i : Nat) :
    (bitCons b n).testBit (i + 1) = n.testBit i := by
  unfold bitCons
  rw [Nat.testBit_succ]
  have hdiv : (2 * n + if b then 1 else 0) / 2 = n := by
    cases b <;> simp <;> omega
  rw [hdiv]

private def natLdiff (a b : Nat) : Nat :=
  Nat.bitwise (fun x y => x && !y) a b

@[simp] private theorem testBit_natLdiff (a b i : Nat) :
    (natLdiff a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold natLdiff
  exact Nat.testBit_bitwise (by rfl) a b i

private def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

@[simp] private theorem intListSum_nil : intListSum [] = 0 := rfl
@[simp] private theorem intListSum_cons (x : Int) (xs : List Int) :
    intListSum (x :: xs) = x + intListSum xs := rfl

end InitCompat

namespace UnitDistancePacked

abbrev Weights := List (Nat × Nat)

def encode (base : Nat) (t : Weights) : Nat :=
  (t.map (fun r => r.2 * base^r.1)).sum

def mass (t : Weights) : Nat := (t.map Prod.snd).sum

def low (split : Nat) (t : Weights) : Weights :=
  t.filter (fun r => r.1 < split)

def high (split : Nat) (t : Weights) : Weights :=
  t.filterMap (fun r => if split ≤ r.1 then some (r.1 - split, r.2) else none)

theorem encode_append (base : Nat) (t u : Weights) :
    encode base (t ++ u) = encode base t + encode base u := by
  simp [encode]

theorem mass_partition (h : Nat) (t : Weights) :
    mass (low h t) + mass (high h t) = mass t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases hr : r.1 < h
    · have hneg : ¬h ≤ r.1 := by omega
      simp [low, high, hr, hneg, mass] at ih ⊢
      omega
    · have hpos : h ≤ r.1 := by omega
      simp [low, high, hr, hpos, mass] at ih ⊢
      omega

theorem encode_partition (base h : Nat) (t : Weights) :
    encode base t = encode base (low h t) + base^h * encode base (high h t) := by
  induction t with
  | nil => simp [encode, low, high]
  | cons r t ih =>
    by_cases hr : r.1 < h
    · have hneg : ¬h ≤ r.1 := by omega
      simp [low, high, hr, hneg, encode] at ih ⊢
      omega
    · have hpos : h ≤ r.1 := by omega
      have hf : base^r.1 = base^h * base^(r.1 - h) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hpos]
      simp [low, high, hr, hpos, encode, hf, Nat.mul_add] at ih ⊢
      rw [ih, ← Nat.mul_assoc, Nat.mul_comm r.2 (base^h), Nat.mul_assoc]
      omega

private theorem encode_le_mul (base k : Nat) (hb : 0 < base) (t : Weights)
    (ht : ∀ r ∈ t, r.1 ≤ k) : encode base t ≤ mass t * base^k := by
  induction t with
  | nil => simp [encode, mass]
  | cons r t ih =>
    simp only [encode, mass, List.map_cons, List.sum_cons, Nat.add_mul]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (ht r List.mem_cons_self))
    · exact ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))

private theorem encode_low_lt {base : Nat} (hb : 0 < base) (h : Nat) (t : Weights)
    (ht : mass t < base) : encode base (low h t) < base^h := by
  cases h with
  | zero =>
    have hnil : ∀ u : Weights, low 0 u = [] := fun u => by
      unfold low
      induction u with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [hnil t, Nat.pow_zero]
    exact Nat.zero_lt_one
  | succ k =>
    have hm : mass (low (k+1) t) < base := by
      have hp := mass_partition (k+1) t
      omega
    have hw := encode_le_mul base k hb (low (k+1) t) fun r hr => by
      have hh := (List.mem_filter.1 hr).2
      have hlt : r.1 < k+1 := of_decide_eq_true hh
      omega
    apply hw.trans_lt
    rw [Nat.pow_succ, Nat.mul_comm (base^k) base]
    exact Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos hb)

theorem encode_low_eq_mod {base : Nat} (hb : 0 < base) (h : Nat) (t : Weights)
    (ht : mass t < base) : encode base t % base^h = encode base (low h t) := by
  rw [encode_partition base h t, Nat.add_comm, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (encode_low_lt hb h t ht)

theorem encode_high_eq_div {base : Nat} (hb : 0 < base) (h : Nat) (t : Weights)
    (ht : mass t < base) : encode base t / base^h = encode base (high h t) := by
  rw [encode_partition base h t, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.div_eq_of_lt (encode_low_lt hb h t ht), Nat.zero_add]

private theorem pow_mod_pred {base : Nat} (hb : 1 < base - 1) (k : Nat) :
    base^k % (base - 1) = 1 := by
  have hb1 : base % (base - 1) = 1 := by
    have hsplit : base = (base - 1) + 1 := by omega
    conv => lhs; arg 1; rw [hsplit]
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hb
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt hb]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hb1, Nat.one_mul, Nat.mod_eq_of_lt hb]

theorem encode_mod_mass {base : Nat} (hb : 1 < base - 1) (t : Weights)
    (ht : mass t < base - 1) : encode base t % (base-1) = mass t := by
  have hmod (u : Weights) : encode base u % (base - 1) = mass u % (base - 1) := by
    induction u with
    | nil => rfl
    | cons r u ih =>
      have htail : (List.map (fun x => x.2 * base ^ x.1) u).sum % (base - 1) =
          (List.map Prod.snd u).sum % (base - 1) := ih
      simp only [encode, mass, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, htail, Nat.mul_mod, pow_mod_pred hb r.1, Nat.mul_one,
        Nat.mod_mod, ← Nat.add_mod]
  rw [hmod t, Nat.mod_eq_of_lt ht]

private theorem encode_low_one (base : Nat) (t : Weights) :
    encode base (low 1 t) = mass (low 1 t) := by
  unfold encode mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have hlt : r.1 < 1 := of_decide_eq_true (List.mem_filter.1 hr).2
  simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)]

theorem encode_mod_zero {base : Nat} (hb : 0 < base) (t : Weights)
    (ht : mass t < base) : encode base t % base = mass (low 1 t) := by
  have h := encode_low_eq_mod hb 1 t ht
  simpa only [Nat.pow_one, encode_low_one] using h

end UnitDistancePacked



namespace UnitDistancePacked

def lane (base word i : Nat) : Nat := (word / base^i) % base

def massAt (i : Nat) (t : Weights) : Nat := mass (t.filter (fun r => r.1 = i))

private theorem mass_at_eq (t : Weights) (i : Nat) :
    mass (low 1 (high i t)) = massAt i t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases h : i ≤ r.1
    · have he : r.1 - i < 1 ↔ r.1 = i := by omega
      by_cases hr : r.1 = i
      · simpa [high, low, massAt, mass, h, hr] using congrArg (r.2 + ·) ih
      · have hz : r.1 - i ≠ 0 := by omega
        simpa [high, low, massAt, mass, h, he, hr, hz] using ih
    · have hh : r.1 ≠ i := by omega
      simpa [high, low, massAt, mass, h, hh] using ih

theorem lane_encode {base : Nat} (hb : 0 < base) (t : Weights) (ht : mass t < base) (i : Nat) :
    lane base (encode base t) i = massAt i t := by
  unfold lane
  rw [encode_high_eq_div hb i t ht, encode_mod_zero hb (high i t), mass_at_eq]
  have hm := mass_partition i t
  omega

theorem testBit_lane {width : Nat} (hw : 0 < width) (word i : Nat) :
    word.testBit i = (lane (2^width) word (i/width)).testBit (i%width) := by
  unfold lane
  rw [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  have hm : decide (i % width < width) = true := decide_eq_true (Nat.mod_lt i hw)
  rw [hm]
  simp only [Bool.true_and]
  rw [Nat.div_add_mod]

theorem testBit_encode {width : Nat} (hw : 0 < width) (t : Weights) (ht : mass t < 2^width) (i : Nat) :
    (encode (2^width) t).testBit i = (massAt (i/width) t).testBit (i%width) := by
  rw [testBit_lane hw, lane_encode (Nat.two_pow_pos _) t ht]

private theorem mass_filter_le (t : Weights) (p : Nat × Nat → Bool) :
    mass (t.filter p) ≤ mass t := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons r t ih =>
    cases e : p r <;>
      simp [mass, e] at ih ⊢ <;> omega

private theorem massAt_filter (t : Weights) (p : Nat → Bool) (i : Nat) :
    massAt i (t.filter (fun r => p r.1)) = if p i then massAt i t else 0 := by
  unfold massAt
  rw [List.filter_filter]
  by_cases hi : p i
  · have h : t.filter (fun x => decide (x.1 = i) && p x.1) = t.filter (fun x => decide (x.1 = i)) := by
      apply List.filter_congr
      intro r _
      by_cases hr : r.1 = i <;> simp [hr, hi]
    rw [h]
    simp [hi]
  · have h : t.filter (fun x => decide (x.1 = i) && p x.1) = [] := by
      apply List.filter_eq_nil_iff.2
      intro r _
      by_cases hr : r.1 = i <;> simp [hr, hi]
    rw [h]
    simp [hi, mass]

theorem encode_filter_by_mask {width : Nat} (hw : 0 < width)
    (t : Weights) (ht : mass t < 2^width) (predicate : Nat → Bool) (mask : Nat)
    (hmask : ∀ i, mask.testBit i = predicate (i/width)) :
    encode (2^width) t &&& mask = encode (2^width) (t.filter fun r => predicate r.1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask, testBit_encode hw t ht,
    testBit_encode hw _ ((mass_filter_le _ _).trans_lt ht), massAt_filter]
  by_cases h : predicate (i/width) <;> simp [h]

end UnitDistancePacked


namespace UnitDistancePacked

private def repeatWord (word period : Nat) : Nat → Nat
  | 0 => word
  | h+1 =>
    let a := repeatWord word period h
    a ||| (a <<< (period * 2^h))

private def lowStripes (width n j : Nat) : Nat :=
  let block := width * 2^j
  repeatWord (2^block-1) (2*block) (n-(j+1))

private def zetaWord (width n : Nat) (a : Nat) : Nat :=
  (List.range n).foldl (fun w j =>
    w + ((w &&& lowStripes width n j) <<< (width * 2^j))) a

private def auditGuards (width : Nat) (rows : List Nat) (allowed : Nat) : Nat × Nat :=
  let n := rows.length
  let guards := repeatWord (2^(width-1)) width n
  let mask := (List.range n).foldl (fun acc i =>
    let stripe := lowStripes width n i
    if allowed.testBit i then
      let row := rows[i]?.getD 0
      (List.range i).foldl (fun curr j =>
        if row.testBit j then curr &&& (stripe ||| lowStripes width n j) else curr) acc
    else acc &&& stripe) guards
  (guards, mask)

end UnitDistancePacked

namespace UnitDistancePacked

private theorem repeatWord_bits {word period : Nat} (hword : word < 2^period)
    (depth i : Nat) :
    (repeatWord word period depth).testBit i =
      (decide (i < period * 2^depth) && word.testBit (i % period)) := by
  induction depth generalizing i with
  | zero =>
    simp only [repeatWord, Nat.pow_zero, Nat.mul_one]
    by_cases hi : i < period
    · simp [hi, Nat.mod_eq_of_lt hi]
    · have hbound : word < 2^i := hword.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi))
      simp [hi, Nat.testBit_lt_two_pow hbound]
  | succ depth ih =>
    simp only [repeatWord, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    let cut := period * 2^depth
    have hsize : period * 2^(depth+1) = 2 * cut := by
      dsimp [cut]
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (period * 2^depth) 2]
    change (decide (i < cut) && word.testBit (i % period) ||
        (decide (cut ≤ i) &&
          (decide (i-cut < cut) && word.testBit ((i-cut) % period)))) =
      (decide (i < period * 2^(depth+1)) && word.testBit (i % period))
    rw [hsize]
    by_cases hi : i < cut
    · have hlt : i < 2*cut := by omega
      simp [hi, hlt, Nat.not_le_of_lt hi]
    · have hl := Nat.le_of_not_gt hi
      have htail : i - cut < cut ↔ i < 2 * cut := by omega
      have hmod : (i-cut)%period = i%period := by
        conv => rhs; arg 1; rw [show i = i - cut + period * 2^depth from (Nat.sub_add_cancel hl).symm]
        exact (Nat.add_mul_mod_self_left _ _ _).symm
      simp [hi, hl, htail, hmod]

theorem lowStripes_bits {width n j : Nat} (hw : 0 < width) (hj : j < n) (i : Nat) :
    (lowStripes width n j).testBit i = (decide (i/width < 2^n) && !(i/width).testBit j) := by
  let block := width * 2^j
  have hb : 0 < block := Nat.mul_pos hw (Nat.two_pow_pos _)
  have hword : 2^block-1 < 2^(2*block) := by
    have hpow : 2^block ≤ 2^(2*block) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hlt := Nat.two_pow_pos block
    omega
  change (repeatWord (2^block-1) (2*block) (n-(j+1))).testBit i = _
  rw [repeatWord_bits hword, Nat.testBit_two_pow_sub_one]
  have hlen : (2 * block) * 2^(n - (j+1)) = width * 2^n := by
    calc
      _ = width * (2^(j+1) * 2^(n-(j+1))) := by
        dsimp [block]
        rw [Nat.pow_succ, Nat.mul_comm 2 (width * 2^j), Nat.mul_assoc width (2^j) 2,
          Nat.mul_assoc width (2^j * 2)]
      _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hj)]
  have hsize : i < width * 2^n ↔ i/width < 2^n := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm width (2^n)]
  have hb' : i % (2*block) < block ↔ i / block % 2 = 0 := by
    have he : (i % (2*block)) / block < 1 ↔ i % (2*block) < block := by
      simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul hb (x := i % (2*block)) (y := 1))
    rw [← he, Nat.mod_mul_left_div_self]
    exact Nat.lt_one_iff
  rw [hlen, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
  change (decide (i < width * 2^n) && decide (i % (2*block) < block)) =
    (decide (i / width < 2^n) && !decide (i / block % 2 = 1))
  rcases Nat.mod_two_eq_zero_or_one (i / block) with h | h <;> simp [hsize, hb', h]

end UnitDistancePacked


namespace UnitDistancePacked

private def zetaTerms (j : Nat) (t : Weights) : Weights :=
  t ++ (t.filter fun r => !r.1.testBit j).map (fun r => (r.1 + 2^j, r.2))

private theorem encode_shift (width h : Nat) (t : Weights) :
    encode (2^width) (t.map fun r => (r.1 + h, r.2)) =
      encode (2^width) t <<< (width * h) := by
  rw [Nat.shiftLeft_eq, Nat.pow_mul]
  induction t with
  | nil => simp [encode]
  | cons r t ih =>
    simp only [encode, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]

private theorem stripe_filter (width n j : Nat) (hw : 0 < width) (hj : j < n)
    (t : Weights) (hbound : ∀ r ∈ t, r.1 < 2^n) (ht : mass t < 2^width) :
    encode (2^width) t &&& lowStripes width n j =
      encode (2^width) (t.filter fun r => !r.1.testBit j) := by
  rw [encode_filter_by_mask hw t ht (fun k => decide (k < 2^n) && !k.testBit j)
    (lowStripes width n j) (lowStripes_bits hw hj)]
  congr 1
  apply List.filter_congr
  intro r hr
  simp [hbound r hr]

private theorem encode_zeta_step (width n j : Nat) (hw : 0 < width) (hj : j < n)
    (t : Weights) (hbound : ∀ r ∈ t, r.1 < 2^n) (ht : mass t < 2^width) :
    encode (2^width) (zetaTerms j t) =
      encode (2^width) t + ((encode (2^width) t &&& lowStripes width n j) <<< (width * 2^j)) := by
  rw [zetaTerms, encode_append, encode_shift, stripe_filter width n j hw hj t hbound ht]

private theorem zetaTerms_mass (j : Nat) (t : Weights) :
    mass (zetaTerms j t) ≤ 2 * mass t := by
  have h := mass_filter_le t (fun r => !r.1.testBit j)
  simp only [zetaTerms, mass, List.map_append, List.sum_append,
    List.map_map, Function.comp_def] at h ⊢
  change (List.map Prod.snd (List.filter (fun r => !r.1.testBit j) t)).sum ≤ _ at h
  exact (Nat.add_le_add_left h _).trans (by omega)

end UnitDistancePacked


namespace UnitDistancePacked

private theorem setBit_of_clear {x j : Nat} (hx : x.testBit j = false) :
    x + 2^j = x ||| 2^j := by
  let b := 2^(j+1)
  let r := x % b
  let q := x / b
  have hr : r < 2^j := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    change (x % 2^(j+1)).testBit i = false
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst i
      simp [hx]
    · simp [show ¬ i < j+1 by omega]
  have hrb : r < b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr' : r + 2^j < b := by
    dsimp [b]
    rw [Nat.pow_succ]
    omega
  have hqr : x = b * q + r := (Nat.div_add_mod _ _).symm
  have hqr' : x + 2^j = b * q + (r + 2^j) := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hqr', Nat.testBit_or, hqr, Nat.testBit_two_pow_mul_add q hrb,
    Nat.testBit_two_pow_mul_add q hr', Nat.testBit_two_pow]
  by_cases hi : i < j+1
  · simp only [hi, ite_true]
    rw [← Nat.or_two_pow_eq_add_of_lt hr, Nat.testBit_or, Nat.testBit_two_pow]
  · have hj : j ≠ i := by omega
    simp [hi, hj]

private theorem zetaTerms_bounded {n j : Nat} (hj : j < n)
    (t : Weights) (ht : ∀ r ∈ t, r.1 < 2^n) :
    ∀ r ∈ zetaTerms j t, r.1 < 2^n := by
  intro r hr
  rw [zetaTerms, List.mem_append] at hr
  rcases hr with hr | hr
  · exact ht _ hr
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have hv' := List.mem_filter.1 hv
    have hbit : v.1.testBit j = false := by simpa using hv'.2
    change v.1 + 2^j < 2^n
    rw [setBit_of_clear hbit]
    exact Nat.or_lt_two_pow (ht v hv'.1)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hj)

end UnitDistancePacked


namespace UnitDistancePacked

private theorem zetaTerms_fold_mass (js : List Nat) (t : Weights) :
    mass (js.foldl (fun w j => zetaTerms j w) t) ≤ mass t * 2^js.length := by
  induction js generalizing t with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    calc
      _ ≤ mass (zetaTerms j t) * 2^js.length := ih _
      _ ≤ (2 * mass t) * 2^js.length := Nat.mul_le_mul_right _ (zetaTerms_mass j t)
      _ = mass t * (2^js.length * 2) := by
        rw [Nat.mul_comm 2 (mass t), Nat.mul_assoc, Nat.mul_comm 2 (2^js.length)]

private theorem zetaTerms_fold_bounded (js : List Nat) (n : Nat) (t : Weights)
    (hjs : ∀ j ∈ js, j < n) (ht : ∀ r ∈ t, r.1 < 2^n) :
    ∀ r ∈ js.foldl (fun w j => zetaTerms j w) t, r.1 < 2^n := by
  induction js generalizing t with
  | nil => exact ht
  | cons j js ih =>
    exact ih _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      (zetaTerms_bounded (hjs j List.mem_cons_self) t ht)

private theorem encode_zeta_fold (width n : Nat) (hw : 0 < width)
    (js : List Nat) (t : Weights) (hjs : ∀ j ∈ js, j < n)
    (hbound : ∀ r ∈ t, r.1 < 2^n) (hmass : mass t * 2^js.length < 2^width) :
    encode (2^width) (js.foldl (fun w j => zetaTerms j w) t) =
      js.foldl (fun w j =>
        w + ((w &&& lowStripes width n j) <<< (width * 2^j))) (encode (2^width) t) := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih =>
    have hj := hjs j List.mem_cons_self
    have hinit : mass t < 2^width := by
      refine Nat.lt_of_le_of_lt ?_ hmass
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hnext : mass (zetaTerms j t) * 2^js.length < 2^width := by
      apply Nat.lt_of_le_of_lt _ hmass
      simpa only [List.length_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using (Nat.mul_le_mul_right (2^js.length) (zetaTerms_mass j t))
    simp only [List.foldl_cons]
    rw [← encode_zeta_step width n j hw hj t hbound hinit]
    exact ih _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      (zetaTerms_bounded hj t hbound) hnext

private theorem zetaWord_eq (width n : Nat) (hw : 0 < width) (t : Weights)
    (hbound : ∀ r ∈ t, r.1 < 2^n) (hmass : mass t * 2^n < 2^width) :
    zetaWord width n (encode (2^width) t) =
      encode (2^width) ((List.range n).foldl (fun w j => zetaTerms j w) t) := by
  apply Eq.symm
  apply encode_zeta_fold width n hw
  · exact fun j hj => List.mem_range.1 hj
  · exact hbound
  · simpa only [List.length_range] using hmass

end UnitDistancePacked


namespace UnitDistancePacked

private theorem bit_at_lane {width j : Nat} (hw : 0 < width) (hj : j < width)
    (word i : Nat) :
    (lane (2^width) word i).testBit j = word.testBit (j + width*i) := by
  rw [testBit_lane hw word, Nat.add_mul_div_left _ _ hw, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]

private theorem high_guard_lane {width n : Nat} (hw : 0 < width) (i : Nat) :
    lane (2^width) (repeatWord (2^(width-1)) width n) i =
      if i < 2^n then 2^(width-1) else 0 := by
  have hx : 2^(width-1) < 2^width := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < width
  · rw [bit_at_lane hw hj, repeatWord_bits hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hindex : j + width*i < width * 2^n ↔ i < 2^n := by
      rw [Nat.mul_comm width (2^n), ← Nat.div_lt_iff_lt_mul hw,
        Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]
    by_cases hi : i < 2^n <;> simp [hi, hindex]
  · have hl := Nat.mod_lt ((repeatWord (2^(width-1)) width n) / (2^width)^i) (Nat.two_pow_pos width)
    have hp : 2^width ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    have hleft : lane (2^width) (repeatWord (2^(width-1)) width n) i < 2^j := hl.trans_le hp
    by_cases hi : i < 2^n <;> simp [hi, Nat.testBit_lt_two_pow hleft,
      Nat.testBit_lt_two_pow (hx.trans_le hp)]

private theorem high_bit_iff {width word : Nat} (hw : 0 < width) (hword : word < 2^width) :
    word.testBit (width-1) = true ↔ 2^(width-1) ≤ word := by
  refine ⟨Nat.ge_two_pow_of_testBit, fun h => Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ width)]

end UnitDistancePacked


namespace UnitDistancePacked

private def encodeVector (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + base * encodeVector base ds

private theorem lane_vector {base : Nat} (hb : 0 < base) (ds : List Nat)
    (hd : ∀ d ∈ ds, d < base) (i : Nat) :
    lane base (encodeVector base ds) i = ds[i]?.getD 0 := by
  induction ds generalizing i with
  | nil => simp [lane, encodeVector]
  | cons d ds ih =>
    have hlt := hd d List.mem_cons_self
    cases i with
    | zero =>
      simp only [lane, encodeVector, Nat.pow_zero, Nat.div_one, List.getElem?_cons_zero, Option.getD_some]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    | succ i =>
      simp only [lane, encodeVector, Nat.pow_succ, List.getElem?_cons_succ]
      rw [Nat.mul_comm (base^i) base, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, Nat.zero_add]
      exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) i

private theorem word_of_vector {width n word : Nat} (hw : 0 < width)
    (hword : ∀ i ≥ n, lane (2^width) word i = 0) :
    word = encodeVector (2^width) ((List.range n).map (lane (2^width) word)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_lane hw word, testBit_lane hw (encodeVector _ _), lane_vector (Nat.two_pow_pos _)]
  · by_cases hj : j/width < n
    · simp [hj]
    · simp [hj, hword _ (Nat.le_of_not_gt hj)]
  · intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem encodeVector_balance (base : Nat) (d : Nat → Nat)
    (p q r : Nat → Nat) (n : Nat)
    (h : ∀ i < n, r i + q i = d i + p i) :
    encodeVector base ((List.range n).map r) + encodeVector base ((List.range n).map q) =
      encodeVector base ((List.range n).map d) + encodeVector base ((List.range n).map p) := by
  induction n generalizing d p q r with
  | zero => simp [encodeVector]
  | succ n ih =>
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, encodeVector]
    have h₁ := h 0 (Nat.zero_lt_succ n)
    have h₂ := ih (fun i => d (i+1)) (fun i => p (i+1)) (fun i => q (i+1)) (fun i => r (i+1))
      (fun i hi => h (i+1) (by omega))
    rw [Nat.add_add_add_comm, Nat.add_add_add_comm (d 0), ← Nat.mul_add, ← Nat.mul_add, h₁, h₂]

end UnitDistancePacked


namespace UnitDistancePacked

private theorem guarded_sub_lane {width n p q : Nat} (hw : 0 < width)
    (hp : ∀ i, lane (2^width) p i < 2^(width-1))
    (hq : ∀ i, lane (2^width) q i < 2^(width-1))
    (hp0 : ∀ i ≥ 2^n, lane (2^width) p i = 0)
    (hq0 : ∀ i ≥ 2^n, lane (2^width) q i = 0) (i : Nat) (hi : i < 2^n) :
    lane (2^width) (repeatWord (2^(width-1)) width n + p - q) i =
      2^(width-1) + lane (2^width) p i - lane (2^width) q i := by
  let base := 2^width
  let guard := 2^(width-1)
  let g := repeatWord guard width n
  let r (i : Nat) := guard + lane base p i - lane base q i
  have hbase : base = guard * 2 := by
    dsimp [base, guard]
    rw [← Nat.pow_succ]
    exact congrArg (2 ^ ·) (by omega)
  have hguard (j : Nat) := high_guard_lane (n := n) hw j
  have hg0 (j : Nat) (hj : j ≥ 2^n) : lane base g j = 0 := by
    simpa [base, g, guard, Nat.not_lt_of_ge hj] using hguard j
  have he (j : Nat) (hj : j < 2^n) :
      r j + lane base q j = lane base g j + lane base p j := by
    have hl : lane base g j = guard := by simpa [base, g, guard, hj] using hguard j
    rw [hl]
    have hqj : lane base q j < guard := hq j
    dsimp [r]
    omega
  have hbal := encodeVector_balance base (lane base g) (lane base p) (lane base q) r (2^n) he
  rw [← word_of_vector hw hg0, ← word_of_vector hw hp0, ← word_of_vector hw hq0] at hbal
  have htotal : g + p - q = encodeVector base ((List.range (2^n)).map r) := by omega
  have hr (j : Nat) : r j < base := by
    have hpj : lane base p j < guard := hp j
    calc
      r j < guard * 2 := by dsimp [r]; omega
      _ = base := hbase.symm
  change lane base (g+p-q) i = r i
  rw [htotal, lane_vector (Nat.two_pow_pos width)]
  · simp [hi]
  · intro d hd
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
    exact hr j

private theorem zeta_lane_zero {width n : Nat} (t : Weights)
    (ht : ∀ r ∈ t, r.1 < 2^n)
    (hm : mass t * 2^n < 2^width) (hw : 0 < width) (i : Nat) (hi : i ≥ 2^n) :
    lane (2^width) (zetaWord width n (encode (2^width) t)) i = 0 := by
  let e := (List.range n).foldl (fun w j => zetaTerms j w) t
  have he := zetaTerms_fold_bounded (List.range n) n t (fun _ hj => List.mem_range.1 hj) ht
  have hmass := zetaTerms_fold_mass (List.range n) t
  rw [List.length_range] at hmass
  rw [zetaWord_eq width n hw t ht hm, lane_encode (Nat.two_pow_pos _) e (Nat.lt_of_le_of_lt hmass hm)]
  unfold massAt
  have he' : e.filter (fun r => r.1 = i) = [] := by
    apply List.filter_eq_nil_iff.2
    intro r hr
    have hl : r.1 < 2^n := he r hr
    simp [show r.1 ≠ i by omega]
  simp [he', mass]

end UnitDistancePacked


namespace UnitDistancePacked

private theorem setBit_xor_of_clear {x j : Nat} (hx : x.testBit j = false) :
    x + 2^j = x ^^^ 2^j := by
  rw [setBit_of_clear hx]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : j = k
  · subst k
    simp [hx]
  · simp [h]

private theorem toggleBit_of {x j : Nat} :
    (x ^^^ 2^j).testBit j = !x.testBit j := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
  cases x.testBit j <;> decide

private theorem massAt_cons (i : Nat) (r : Nat × Nat) (t : Weights) :
    massAt i (r :: t) = (if r.1 = i then r.2 else 0) + massAt i t := by
  by_cases h : r.1 = i <;> simp [massAt, mass, h]

private theorem massAt_append (i : Nat) (t u : Weights) :
    massAt i (t ++ u) = massAt i t + massAt i u := by
  simp [massAt, mass]

private theorem massAt_copy (j i : Nat) (t : Weights) :
    massAt i ((t.filter fun r => !r.1.testBit j).map (fun r => (r.1 + 2^j, r.2))) =
      if i.testBit j then massAt (i ^^^ 2^j) t else 0 := by
  induction t with
  | nil => simp [massAt, mass]
  | cons r t ih =>
    have hc : (r.1 ^^^ 2^j = i) ↔ r.1 = (i ^^^ 2^j) := by
      constructor <;> intro h
      · rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    cases hr : r.1.testBit j
    · have hadd := setBit_xor_of_clear hr
      have hfalse (hi : i.testBit j = false) : r.1 ^^^ 2^j ≠ i := by
        intro h
        have he := congrArg (fun p : Nat => p.testBit j) h
        simp [hr, hi] at he
      cases hi : i.testBit j
      · simp [hr, hi, ih, massAt_cons, hadd, hfalse hi]
      · simp [hr, hi, ih, massAt_cons, hadd, hc]
    · have hfalse (hi : i.testBit j = true) : r.1 ≠ i ^^^ 2^j := by
        intro h
        have he := congrArg (fun p : Nat => p.testBit j) h
        simp [hr, hi] at he
      cases hi : i.testBit j
      · simp [hr, hi, ih]
      · simp [hr, hi, ih, massAt_cons, hfalse hi]

private theorem massAt_zetaTerms (j i : Nat) (t : Weights) :
    massAt i (zetaTerms j t) =
      massAt i t + if i.testBit j then massAt (i ^^^ 2^j) t else 0 := by
  rw [zetaTerms, massAt_append, massAt_copy]

end UnitDistancePacked


namespace UnitDistancePacked

private def Reachable (k source target : Nat) : Prop :=
  (∀ j < k, source.testBit j = true → target.testBit j = true) ∧
  ∀ j ≥ k, source.testBit j = target.testBit j

private theorem reachable_zero (source target : Nat) :
    Reachable 0 source target ↔ source = target := by
  constructor
  · intro h
    exact Nat.eq_of_testBit_eq fun j => h.2 j (Nat.zero_le j)
  · rintro rfl
    exact ⟨fun _ _ h => h, fun _ _ => rfl⟩

private theorem testBit_xor_other {i j : Nat} (h : i ≠ j) (x : Nat) :
    (x ^^^ 2^i).testBit j = x.testBit j := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne h]
  cases x.testBit j <;> decide

private theorem reachable_succ (k a b : Nat) :
    Reachable (k+1) a b ↔
      Reachable k a b ∨ (b.testBit k = true ∧ Reachable k a (b ^^^ 2^k)) := by
  constructor
  · intro h
    by_cases hab : a.testBit k = b.testBit k
    · exact Or.inl ⟨fun j hj => h.1 j (by omega), fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with h₁ | h₁
        · simpa [← h₁] using hab
        · exact h.2 j (by omega)⟩
    · have ha : a.testBit k = false := by
        cases e : a.testBit k
        · rfl
        · exact False.elim (hab (e.trans (h.1 k (by omega) e).symm))
      have hb : b.testBit k = true := by
        cases e : b.testBit k
        · exact False.elim (hab (ha.trans e.symm))
        · rfl
      refine Or.inr ⟨hb, ⟨?_, ?_⟩⟩
      · intro j hj hja
        rw [testBit_xor_other (by omega : k ≠ j)]
        exact h.1 j (by omega) hja
      · intro j hj
        rcases Nat.eq_or_lt_of_le hj with h₁ | h₁
        · subst j
          simp [ha, hb]
        · rw [testBit_xor_other (by omega : k ≠ j)]
          exact h.2 j (by omega)
  · intro h
    rcases h with h | ⟨hb, h⟩
    · refine ⟨?_, fun j hj => h.2 j (by omega)⟩
      intro j hj hja
      by_cases hlt : j < k
      · exact h.1 j hlt hja
      · rwa [← h.2 j (by omega)]
    · refine ⟨?_, ?_⟩
      · intro j hj hja
        by_cases hlt : j < k
        · have ht := h.1 j hlt hja
          rwa [testBit_xor_other (by omega : k ≠ j)] at ht
        · rwa [show j = k by omega]
      · intro j hj
        have ht := h.2 j (by omega)
        rwa [testBit_xor_other (by omega : k ≠ j)] at ht

private theorem reachable_disjoint (k a b : Nat)
    (h : Reachable k a b) (h' : Reachable k a (b ^^^ 2^k)) : False := by
  have s := (h.2 k (Nat.le_refl _)).symm.trans (h'.2 k (Nat.le_refl _))
  rw [toggleBit_of] at s
  cases e : b.testBit k <;> simp [e] at s

end UnitDistancePacked


namespace UnitDistancePacked

open Classical

private noncomputable def massWhere (p : Nat → Prop) (t : Weights) : Nat :=
  (t.map fun r => if p r.1 then r.2 else 0).sum

private theorem massWhere_cons (p : Nat → Prop) (r : Nat × Nat) (t : Weights) :
    massWhere p (r :: t) = (if p r.1 then r.2 else 0) + massWhere p t := rfl

private theorem massWhere_eq (I : Nat) (t : Weights) :
    massWhere (· = I) t = massAt I t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    rw [massWhere_cons, massAt_cons, ih]
    by_cases h : r.1 = I <;> simp [h]

private theorem massWhere_reach_succ (k I : Nat) (t : Weights) :
    massWhere (Reachable (k+1) · I) t =
      massWhere (Reachable k · I) t +
        if I.testBit k then massWhere (Reachable k · (I ^^^ 2^k)) t else 0 := by
  induction t with
  | nil => cases I.testBit k <;> rfl
  | cons r t ih =>
    simp only [massWhere_cons]
    rw [ih, reachable_succ k r.1 I]
    by_cases h₁ : Reachable k r.1 I
    · have h₂ : ¬Reachable k r.1 (I ^^^ 2^k) :=
        fun h => reachable_disjoint k r.1 I h₁ h
      cases hi : I.testBit k <;> simp [h₁, h₂, Nat.add_assoc]
    · cases hi : I.testBit k
      · simp [h₁]
      · simp [h₁, Nat.add_left_comm]

private theorem massAt_zeta_range (k I : Nat) (t : Weights) :
    massAt I ((List.range k).foldl (fun w j => zetaTerms j w) t) =
      massWhere (Reachable k · I) t := by
  induction k generalizing I with
  | zero =>
    change massAt I t = _
    rw [show (Reachable 0 · I) = (· = I) from funext (fun a => propext (reachable_zero a I)),
      massWhere_eq]
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [massAt_zetaTerms, ih, ih, massWhere_reach_succ]

def submask (m I : Nat) : Prop := m &&& I = m

theorem submask_iff (m I : Nat) :
    submask m I ↔ ∀ j, m.testBit j = true → I.testBit j = true := by
  constructor
  · intro h j hj
    have hh := congrArg (fun n => Nat.testBit n j) h
    simpa only [Nat.testBit_and, hj, Bool.true_and] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases e : m.testBit j
    · simp
    · simp only [Bool.true_and]
      exact h j e

private theorem reachable_full {n a I : Nat} (ha : a < 2^n) (hI : I < 2^n) :
    Reachable n a I ↔ submask a I := by
  have off {m : Nat} (hm : m < 2^n) {k : Nat} (hk : n ≤ k) :
      m.testBit k = false :=
    Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  rw [submask_iff]
  constructor
  · intro h k hs
    by_cases hk : k < n
    · exact h.1 k hk hs
    · simp [off ha (Nat.le_of_not_gt hk)] at hs
  · intro h
    exact ⟨fun k _ => h k, fun k hk => (off ha hk).trans (off hI hk).symm⟩

private theorem massWhere_congr (p q : Nat → Prop) (t : Weights)
    (h : ∀ r ∈ t, p r.1 ↔ q r.1) : massWhere p t = massWhere q t := by
  unfold massWhere
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [h r hr]

private theorem zeta_submask_lane (width n : Nat) (hw : 0 < width) (t : Weights)
    (hbound : ∀ r ∈ t, r.1 < 2^n) (hmass : mass t * 2^n < 2^width)
    (I : Nat) (hI : I < 2^n) :
    lane (2^width) (zetaWord width n (encode (2^width) t)) I = massWhere (submask · I) t := by
  have h := zetaTerms_fold_mass (List.range n) t
  rw [List.length_range] at h
  rw [zetaWord_eq width n hw t hbound hmass,
    lane_encode (Nat.two_pow_pos _) _ (h.trans_lt hmass), massAt_zeta_range]
  apply massWhere_congr
  exact fun r hr => reachable_full (hbound r hr) hI

end UnitDistancePacked


namespace UnitDistancePacked

private theorem foldl_preserves {α β : Type} (p : α → Prop) (f : α → β → α)
    (a : α) (xs : List β) (ha : p a)
    (hf : ∀ b ∈ xs, ∀ curr, p curr → p (f curr b)) :
    p (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b xs ih =>
    exact ih (f a b) (hf b List.mem_cons_self a ha)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

private theorem valid_guard_bit {width : Nat} (hw : 0 < width) (rows : List Nat)
    (allowed mask : Nat) (hmask : mask < 2^rows.length)
    (ha : ∀ i < rows.length, mask.testBit i = true → allowed.testBit i = true)
    (he : ∀ i < rows.length, ∀ j < i, (rows[i]?.getD 0).testBit j = true →
      mask.testBit i = false ∨ mask.testBit j = false) :
    (auditGuards width rows allowed).2.testBit (width-1 + width*mask) = true := by
  let n := rows.length
  let index := width-1 + width*mask
  have hwidth : width-1 < width := by omega
  have hindex : index/width = mask := by
    dsimp [index]
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hwidth, Nat.zero_add]
  have guard : (repeatWord (2^(width-1)) width n).testBit index = true := by
    rw [← bit_at_lane hw hwidth, high_guard_lane hw]
    have hmn : mask < 2^n := hmask
    simp only [hmn, ↓reduceIte, Nat.testBit_two_pow_self]
  have stripe (i : Nat) (hi : i < n) :
      (lowStripes width n i).testBit index = !mask.testBit i := by
    rw [lowStripes_bits hw hi, hindex]
    simp [hmask, n]
  unfold auditGuards
  refine foldl_preserves (fun (a : Nat) => a.testBit index = true) _ _ _ guard ?_
  intro i hi current hcurrent
  have hin := List.mem_range.1 hi
  dsimp only
  split
  · refine foldl_preserves (fun (a : Nat) => a.testBit index = true) _ _ _ hcurrent ?_
    intro j hj curr hcurr
    have hji := List.mem_range.1 hj
    split
    · rename_i hv
      rw [Nat.testBit_and, Nat.testBit_or, stripe i hin, stripe j (hji.trans hin)]
      rcases he i hin j hji hv with hx | hx <;> simp [hcurr, hx]
    · exact hcurr
  · rename_i hv
    have hm : mask.testBit i = false := by
      cases hc : mask.testBit i
      · rfl
      · exact False.elim (hv (ha i hin hc))
    have hstripe : (lowStripes width rows.length i).testBit index = !mask.testBit i := stripe i hin
    simp [Nat.testBit_and, hstripe, hcurrent, hm]

end UnitDistancePacked


namespace UnitDistancePacked

abbrev Terms := List (Nat × Int)

private def positiveTerms (t : Terms) : Weights :=
  t.filterMap fun r => if 0 ≤ r.2 then some (r.1, r.2.toNat) else none

private def negativeTerms (t : Terms) : Weights :=
  t.filterMap fun r => if 0 ≤ r.2 then none else some (r.1, (-r.2).toNat)

private def packAdd (width : Nat) (a : Nat × Nat) (r : Nat × Int) : Nat × Nat :=
  if 0 ≤ r.2 then (a.1 + (r.2.toNat <<< (width*r.1)), a.2)
  else (a.1, a.2 + ((-r.2).toNat <<< (width*r.1)))

def packWords (width : Nat) (t : Terms) : Nat × Nat :=
  t.foldl (packAdd width) (0, 0)

private theorem packFold_eq (width : Nat) (t : Terms) (a : Nat × Nat) :
    t.foldl (packAdd width) a =
      (a.1 + encode (2^width) (positiveTerms t), a.2 + encode (2^width) (negativeTerms t)) := by
  induction t generalizing a with
  | nil => simp [positiveTerms, negativeTerms, encode]
  | cons r t ih =>
    rw [List.foldl_cons, ih]
    by_cases hr : 0 ≤ r.2 <;>
      simp [packAdd, encode, positiveTerms, negativeTerms, hr, Nat.shiftLeft_eq, Nat.pow_mul, Nat.add_assoc]

private theorem packWords_eq (width : Nat) (t : Terms) :
    packWords width t =
      (encode (2^width) (positiveTerms t), encode (2^width) (negativeTerms t)) := by
  simpa only [packWords, Nat.zero_add] using packFold_eq width t (0,0)

def totalMass (t : Terms) : Nat := (t.map (fun r => r.2.natAbs)).sum

private theorem absMass_bound (t : Terms) :
    mass (positiveTerms t) + mass (negativeTerms t) = totalMass t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases hr : 0 ≤ r.2
    · have hh : r.2.toNat = r.2.natAbs := by omega
      simp [positiveTerms, negativeTerms, mass, totalMass, hr, hh] at ih ⊢
      omega
    · have hh : (-r.2).toNat = r.2.natAbs := by omega
      simp [positiveTerms, negativeTerms, mass, totalMass, hr, hh] at ih ⊢
      omega

private theorem terms_bounded (n : Nat) (t : Terms)
    (ht : ∀ r ∈ t, r.1 < 2^n) :
    (∀ r ∈ positiveTerms t, r.1 < 2^n) ∧ (∀ r ∈ negativeTerms t, r.1 < 2^n) := by
  constructor <;> intro r hr
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hr
    by_cases h : 0 ≤ x.2
    · simp [h] at e
      rw [← e]
      exact ht x hx
    · simp [h] at e
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hr
    by_cases h : 0 ≤ x.2
    · simp [h] at e
    · simp [h] at e
      rw [← e]
      exact ht x hx

instance (m I : Nat) : Decidable (submask m I) :=
  inferInstanceAs (Decidable (_ = _))

def score (I : Nat) (t : Terms) : Int :=
  intListSum (t.map fun r => if submask r.1 I then r.2 else 0)

private theorem score_split (I : Nat) (t : Terms) :
    score I t = (massWhere (submask · I) (positiveTerms t) : Int) -
      (massWhere (submask · I) (negativeTerms t) : Int) := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    simp only [score, List.map_cons, intListSum_cons] at ih ⊢
    by_cases hr : 0 ≤ r.2 <;>
      by_cases hm : submask r.1 I <;>
      simp [positiveTerms, negativeTerms, hr, massWhere_cons, hm] at ih ⊢ <;>
      omega

def auditPacked (width : Nat) (rows : List Nat) (allowed : Nat) (packed : Nat × Nat) : Bool :=
  let n := rows.length
  let (p, q) := packed
  let (g, valid) := auditGuards width rows allowed
  let word := g + zetaWord width n p - zetaWord width n q
  word &&& valid == valid

private theorem zeta_lane_lt_guard (width n : Nat) (hw : 0 < width) (t : Weights)
    (ht : ∀ r ∈ t, r.1 < 2^n)
    (hm : mass t * 2^n < 2^(width-1)) (i : Nat) :
    lane (2^width) (zetaWord width n (encode (2^width) t)) i < 2^(width-1) := by
  have hg : 2^(width-1) ≤ 2^width := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h := zetaTerms_fold_mass (List.range n) t
  rw [List.length_range] at h
  rw [zetaWord_eq width n hw t ht (hm.trans_le hg),
    lane_encode (Nat.two_pow_pos _) _ ((h.trans_lt hm).trans_le hg)]
  exact (mass_filter_le _ _).trans_lt (h.trans_lt hm)

theorem auditPacked_sound {width : Nat} (hw : 0 < width) (rows : List Nat)
    (allowed : Nat) (t : Terms) (hcheck : auditPacked width rows allowed (packWords width t) = true)
    (hterms : ∀ r ∈ t, r.1 < 2^rows.length)
    (hmass : totalMass t * 2^rows.length < 2^(width-1))
    (I : Nat) (hI : I < 2^rows.length)
    (ha : ∀ i < rows.length, I.testBit i = true → allowed.testBit i = true)
    (he : ∀ i < rows.length, ∀ j < i, (rows[i]?.getD 0).testBit j = true →
      I.testBit i = false ∨ I.testBit j = false) : 0 ≤ score I t := by
  let n := rows.length

  obtain ⟨hp, hq⟩ := terms_bounded n t hterms
  have hgt : 2^(width-1) ≤ 2^width := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hm := absMass_bound t
  have hmp : mass (positiveTerms t) * 2^n < 2^(width-1) :=
    (Nat.mul_le_mul_right _ (show mass (positiveTerms t) ≤ totalMass t by omega)).trans_lt hmass
  have hmq : mass (negativeTerms t) * 2^n < 2^(width-1) :=
    (Nat.mul_le_mul_right _ (show mass (negativeTerms t) ≤ totalMass t by omega)).trans_lt hmass
  let P := zetaWord width n (encode (2^width) (positiveTerms t))
  let Q := zetaWord width n (encode (2^width) (negativeTerms t))
  let G := repeatWord (2^(width-1)) width n
  let V := (auditGuards width rows allowed).2
  simp only [auditPacked, packWords_eq, beq_iff_eq] at hcheck
  change (G + P - Q) &&& V = V at hcheck
  let idx := width-1 + width*I
  have hv : V.testBit idx = true := valid_guard_bit hw rows allowed I hI ha he
  have hb := congrArg (fun w : Nat => w.testBit idx) hcheck
  simp only [Nat.testBit_and, hv, Bool.and_true] at hb
  have ht : width-1 < width := by omega
  change (G + P - Q).testBit (width-1 + width*I) = true at hb
  rw [← bit_at_lane hw ht] at hb
  have hguard := (high_bit_iff hw (Nat.mod_lt _ (Nat.two_pow_pos width))).1 hb
  change 2^(width-1) ≤ lane (2^width) (G + P - Q) I at hguard
  rw [guarded_sub_lane hw (zeta_lane_lt_guard width n hw _ hp hmp)
    (zeta_lane_lt_guard width n hw _ hq hmq)
    (zeta_lane_zero _ hp (hmp.trans_le hgt) hw)
    (zeta_lane_zero _ hq (hmq.trans_le hgt) hw) I hI] at hguard
  rw [zeta_submask_lane width n hw _ hp (hmp.trans_le hgt) I hI,
      zeta_submask_lane width n hw _ hq (hmq.trans_le hgt) I hI] at hguard
  rw [score_split]
  have hgpos := Nat.two_pow_pos (width-1)
  omega

end UnitDistancePacked


namespace UnitDistancePacked

private def restrictMask (free : List Nat) (m : Nat) : Nat :=
  match free with
  | [] => 0
  | v :: vs => bitCons (m.testBit v) (restrictMask vs m)

private theorem restrictMask_lt (free : List Nat) (m : Nat) :
    restrictMask free m < 2^free.length := by
  induction free with
  | nil => simp [restrictMask]
  | cons v vs ih => simp only [restrictMask, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2]; exact bitCons_lt ih

private theorem testBit_restrictMask (free : List Nat) (m i : Nat) (hi : i < free.length) :
    (restrictMask free m).testBit i = m.testBit (free[i]'hi) := by
  induction free generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => rw [restrictMask, testBit_bitCons_zero]; rfl
    | succ i =>
      rw [restrictMask, testBit_bitCons_succ]
      exact ih i (by simpa using hi)

private def freeMask : List Nat → Nat
  | [] => 0
  | v :: vs => 2^v ||| freeMask vs

private theorem testBit_freeMask (free : List Nat) (j : Nat) :
    (freeMask free).testBit j = true ↔ j ∈ free := by
  induction free with
  | nil => simp [freeMask]
  | cons v vs ih =>
    simp only [freeMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def AgreesOutside (free : List Nat) (fixed I : Nat) : Prop :=
  ∀ j ∉ free, I.testBit j = fixed.testBit j

private theorem submask_restrict (free : List Nat) (fixed I m : Nat)
    (hI : AgreesOutside free fixed I) :
    submask m I ↔ submask m (fixed ||| freeMask free) ∧
      submask (restrictMask free m) (restrictMask free I) := by
  simp only [submask_iff]
  constructor
  · intro h
    constructor
    · intro j hj
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hjf : j ∈ free
      · exact Or.inr ((testBit_freeMask free j).2 hjf)
      · exact Or.inl ((hI j hjf).symm.trans (h j hj))
    · intro i hi
      by_cases hib : i < free.length
      · rw [testBit_restrictMask free m i hib] at hi
        rw [testBit_restrictMask free I i hib]
        exact h _ hi
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hib)
        simp [Nat.testBit_lt_two_pow ((restrictMask_lt free m).trans_le hpow)] at hi
  · rintro ⟨hallowed, hproj⟩ j hj
    by_cases hm : j ∈ free
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
      have hb : (restrictMask free m).testBit i = true := by
        rw [testBit_restrictMask free m i hi, he, hj]
      have h := hproj i hb
      rwa [testBit_restrictMask free I i hi, he] at h
    · have hbit : (freeMask free).testBit j = false := by
        cases h : (freeMask free).testBit j
        · rfl
        · exact False.elim (hm ((testBit_freeMask free j).1 h))
      have hf := hallowed j hj
      rw [Nat.testBit_or, hbit, Bool.or_false] at hf
      exact (hI j hm).trans hf

private def projectTerms (free : List Nat) (fixed : Nat) (t : Terms) : Terms :=
  let allowed := fixed ||| freeMask free
  t.filterMap fun r =>
    if submask r.1 allowed then some (restrictMask free r.1, r.2) else none

private theorem score_projectTerms (free : List Nat) (fixed I : Nat) (t : Terms)
    (hi : AgreesOutside free fixed I) :
    score (restrictMask free I) (projectTerms free fixed t) = score I t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    have hm := submask_restrict free fixed I r.1 hi
    by_cases h : submask r.1 (fixed ||| freeMask free)
    · have he : submask r.1 I ↔ submask (restrictMask free r.1) (restrictMask free I) := by
        rw [hm, and_iff_right h]
      simp [projectTerms, h, score, he] at ih ⊢
      rw [ih]
    · have hn : ¬submask r.1 I := fun e => h (hm.1 e).1
      simpa [projectTerms, score, h, hn] using ih

private def restrictRows (adj : Nat → Nat) (free : List Nat) : List Nat :=
  free.map fun i => restrictMask free (adj i)

def Independent (adj : Nat → Nat) (I : Nat) : Prop :=
  ∀ i j, (adj i).testBit j = true → I.testBit i = true → I.testBit j = false

private theorem restriction_independent (adj : Nat → Nat) (free : List Nat) (I : Nat)
    (hI : Independent adj I) (i : Nat) (hi : i < (restrictRows adj free).length)
    (j : Nat) (hj : j < i)
    (he : ((restrictRows adj free)[i]?.getD 0).testBit j = true) :
    (restrictMask free I).testBit i = false ∨ (restrictMask free I).testBit j = false := by
  have hi' : i < free.length := by simpa [restrictRows] using hi
  have hj' : j < free.length := hj.trans hi'
  rw [restrictRows, List.getElem?_map, List.getElem?_eq_getElem hi',
    Option.map_some, Option.getD_some, testBit_restrictMask free _ j hj'] at he
  rw [testBit_restrictMask free I i hi', testBit_restrictMask free I j hj']
  cases hh : I.testBit (free[i]'hi')
  · exact Or.inl rfl
  · exact Or.inr (hI _ _ he hh)

def omitVertex (free : List Nat) (v : Nat) : List Nat :=
  free.filter fun w => w ≠ v

def omitNeighbors (adj : Nat → Nat) (free : List Nat) (v : Nat) : List Nat :=
  free.filter fun w => (decide (w ≠ v)) && !(adj v).testBit w

def exclude (fixed v : Nat) : Nat := natLdiff fixed (2^v)

def includeVertex (adj : Nat → Nat) (fixed v : Nat) : Nat :=
  natLdiff fixed (adj v) ||| 2^v

def NonnegativeOn (adj : Nat → Nat) (free : List Nat) (fixed : Nat) (t : Terms) : Prop :=
  ∀ I, Independent adj I → AgreesOutside free fixed I → 0 ≤ score I t

theorem nonnegative_branch (adj : Nat → Nat) (free : List Nat) (fixed v : Nat) (t : Terms)
    (hoff : NonnegativeOn adj (omitVertex free v) (exclude fixed v) t)
    (hon : NonnegativeOn adj (omitNeighbors adj free v) (includeVertex adj fixed v) t) :
    NonnegativeOn adj free fixed t := by
  intro I hi hag
  cases hv : I.testBit v
  · apply hoff I hi
    intro j hj
    by_cases e : j = v
    · subst j
      simp [exclude, hv]
    · have hfree : j ∉ free := fun h => hj (List.mem_filter.2 ⟨h, by simp [e]⟩)
      simpa [exclude, Nat.testBit_two_pow_of_ne (Ne.symm e)] using hag j hfree
  · apply hon I hi
    intro j hj
    by_cases e : j = v
    · subst j
      simp [includeVertex, hv]
    · cases hn : (adj v).testBit j
      · have hfree : j ∉ free := fun h => hj (List.mem_filter.2 ⟨h, by simp [e, hn]⟩)
        simpa [includeVertex, hn, Nat.testBit_two_pow_of_ne (Ne.symm e)] using hag j hfree
      · have hj' := hi v j hn hv
        simp [includeVertex, hn, hj', Nat.testBit_two_pow_of_ne (Ne.symm e)]

theorem nonnegative_unconstrained (adj : Nat → Nat) (n : Nat) (t : Terms)
    (h : NonnegativeOn adj (List.range n) 0 t) (I : Nat)
    (hi : Independent adj I) (hb : I < 2^n) :
    0 ≤ score I t := by
  apply h I hi
  intro j hj
  have hle : n ≤ j := Nat.le_of_not_gt (fun h => hj (List.mem_range.2 h))
  rw [Nat.zero_testBit]
  exact Nat.testBit_lt_two_pow
    (hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle))

end UnitDistancePacked


namespace UnitDistancePacked

private def addProjection (width : Nat) (free : List Nat) (allowed : Nat)
    (a : Nat × Nat) (r : Nat × Int) : Nat × Nat :=
  if submask r.1 allowed then packAdd width a (restrictMask free r.1, r.2) else a

private def packProjected (width : Nat) (free : List Nat) (fixed : Nat)
    (blocks : List Terms) : Nat × Nat :=
  let add := addProjection width free (fixed ||| freeMask free)
  blocks.foldl (fun a b => b.foldl add a) (0, 0)

def checkProjected (width : Nat) (adj : Nat → Nat) (free : List Nat)
    (fixed : Nat) (blocks : List Terms) : Bool :=
  let n := free.length
  let (p, q) := packProjected width free fixed blocks
  let (g, valid) := auditGuards width (restrictRows adj free) (2^n-1)
  let word := g + zetaWord width n p - zetaWord width n q
  word &&& valid == valid

private theorem packProjected_eq (width : Nat) (free : List Nat) (fixed : Nat)
    (blocks : List Terms) :
    packProjected width free fixed blocks =
      packWords width (projectTerms free fixed blocks.flatten) := by
  let a := addProjection width free (fixed ||| freeMask free)
  have h₁ (t : Terms) (w : Nat × Nat) :
      t.foldl a w = (projectTerms free fixed t).foldl (packAdd width) w := by
    induction t generalizing w with
    | nil => rfl
    | cons r t ih =>
      rw [List.foldl_cons, ih]
      by_cases hr : submask r.1 (fixed ||| freeMask free) <;>
        simp [a, addProjection, projectTerms, hr]
  have h₂ (w : Nat × Nat) :
      blocks.foldl (fun w b => b.foldl a w) w =
      blocks.flatten.foldl a w := by
    induction blocks generalizing w with
    | nil => rfl
    | cons b bs ih => simp only [List.foldl_cons, ih, List.flatten_cons, List.foldl_append]
  exact (h₂ (0,0)).trans (h₁ blocks.flatten (0,0))

private theorem projectTerms_support (free : List Nat) (fixed : Nat) (t : Terms) :
    ∀ r ∈ projectTerms free fixed t, r.1 < 2^free.length := by
  intro r hr
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 hr
  by_cases ha : submask s.1 (fixed ||| freeMask free)
  · simp [ha] at hs
    rw [← hs]
    exact restrictMask_lt free s.1
  · simp [ha] at hs

private theorem projectTerms_mass (free : List Nat) (fixed : Nat) (t : Terms) :
    totalMass (projectTerms free fixed t) ≤ totalMass t := by
  induction t with
  | nil => simp [projectTerms, totalMass]
  | cons r rs ih =>
    by_cases h : submask r.1 (fixed ||| freeMask free) <;>
      simp [projectTerms, totalMass, h] at ih ⊢ <;> omega

theorem checkProjected_sound {width : Nat} (hw : 0 < width)
    (adj : Nat → Nat) (free : List Nat) (fixed : Nat) (blocks : List Terms)
    (hm : totalMass blocks.flatten * 2^free.length < 2^(width-1))
    (hc : checkProjected width adj free fixed blocks = true) :
    NonnegativeOn adj free fixed blocks.flatten := by
  intro I hI hag
  rw [← score_projectTerms free fixed I _ hag]
  let rows := restrictRows adj free
  have hlen : rows.length = free.length := by simp [rows, restrictRows]
  have hcore : auditPacked width rows (2^free.length-1)
      (packWords width (projectTerms free fixed blocks.flatten)) = true := by
    rw [← packProjected_eq]
    unfold auditPacked checkProjected at *
    rwa [hlen]
  apply auditPacked_sound hw rows _ _ hcore
  · intro r hr
    rw [hlen]
    exact projectTerms_support free fixed _ r hr
  · rw [hlen]
    exact (Nat.mul_le_mul_right _ (projectTerms_mass free fixed _)).trans_lt hm
  · rw [hlen]
    exact restrictMask_lt free I
  · intro i hi _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi.trans_eq hlen
  · exact fun i hi j hj => restriction_independent adj free I hI i hi j hj

end UnitDistancePacked



namespace Erdos1070UnitDistCore

-- ============================================================================
-- Section 1. Strict WHNF Quadratic Extension Ring Tower K0 = Int, K1, K2, K3, K4
-- ============================================================================

structure K1 where
  a : Int
  b : Int
  deriving DecidableEq

def k1Zero : K1 := ⟨0, 0⟩
def k1OfInt (n : Int) : K1 := ⟨n, 0⟩
def k1Add : K1 → K1 → K1
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨Int.add xa ya, Int.add xb yb⟩
def k1Sub : K1 → K1 → K1
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨Int.sub xa ya, Int.sub xb yb⟩
def k1Neg : K1 → K1
  | ⟨xa, xb⟩ => ⟨Int.neg xa, Int.neg xb⟩
def k1Mul : K1 → K1 → K1
  | ⟨xa, xb⟩, ⟨ya, yb⟩ =>
    ⟨Int.add (Int.mul xa ya) (Int.mul 3 (Int.mul xb yb)), Int.add (Int.mul xa yb) (Int.mul xb ya)⟩

structure K2 where
  a : K1
  b : K1
  deriving DecidableEq

def k2Zero : K2 := ⟨k1Zero, k1Zero⟩
def k2OfInt (n : Int) : K2 := ⟨k1OfInt n, k1Zero⟩
def k2Add : K2 → K2 → K2
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨k1Add xa ya, k1Add xb yb⟩
def k2Sub : K2 → K2 → K2
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨k1Sub xa ya, k1Sub xb yb⟩
def k2Scale11 : K1 → K1
  | ⟨xa, xb⟩ => ⟨Int.mul 11 xa, Int.mul 11 xb⟩
def k2Mul : K2 → K2 → K2
  | ⟨xa, xb⟩, ⟨ya, yb⟩ =>
    ⟨k1Add (k1Mul xa ya) (k2Scale11 (k1Mul xb yb)),
     k1Add (k1Mul xa yb) (k1Mul xb ya)⟩

structure K3 where
  a : K2
  b : K2
  deriving DecidableEq

def k3Zero : K3 := ⟨k2Zero, k2Zero⟩
def k3OfInt (n : Int) : K3 := ⟨k2OfInt n, k2Zero⟩
def k3Add : K3 → K3 → K3
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨k2Add xa ya, k2Add xb yb⟩
def k3Sub : K3 → K3 → K3
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨k2Sub xa ya, k2Sub xb yb⟩
def k3Scale5 : K2 → K2
  | ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩ =>
    ⟨⟨Int.mul 5 x0, Int.mul 5 x1⟩, ⟨Int.mul 5 x2, Int.mul 5 x3⟩⟩
def k3Mul : K3 → K3 → K3
  | ⟨xa, xb⟩, ⟨ya, yb⟩ =>
    ⟨k2Add (k2Mul xa ya) (k3Scale5 (k2Mul xb yb)),
     k2Add (k2Mul xa yb) (k2Mul xb ya)⟩

def rad4K3 : K3 := ⟨⟨⟨830, 0⟩, ⟨0, 158⟩⟩, k2Zero⟩

structure K4 where
  a : K3
  b : K3
  deriving DecidableEq

def k4Zero : K4 := ⟨k3Zero, k3Zero⟩
def k4OfInt (n : Int) : K4 := ⟨k3OfInt n, k3Zero⟩
def k4Add : K4 → K4 → K4
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨k3Add xa ya, k3Add xb yb⟩
def k4Sub : K4 → K4 → K4
  | ⟨xa, xb⟩, ⟨ya, yb⟩ => ⟨k3Sub xa ya, k3Sub xb yb⟩
def k4Mul : K4 → K4 → K4
  | ⟨xa, xb⟩, ⟨ya, yb⟩ =>
    ⟨k3Add (k3Mul xa ya) (k3Mul rad4K3 (k3Mul xb yb)),
     k3Add (k3Mul xa yb) (k3Mul xb ya)⟩

abbrev Pt2 := K2 × K2
abbrev Pt4 := K4 × K4

def k2Square : K2 → K2
  | x => k2Mul x x
def k4Square : K4 → K4
  | x => k4Mul x x

def sqDist2 : Pt2 → Pt2 → K2
  | (px, py), (qx, qy) =>
    k2Add (k2Square (k2Sub px qx)) (k2Square (k2Sub py qy))

def sqDist4 : Pt4 → Pt4 → K4
  | (px, py), (qx, qy) =>
    k4Add (k4Square (k4Sub px qx)) (k4Square (k4Sub py qy))

def cross4 : Pt4 → Pt4 → Pt4 → K4
  | (ox, oy), (ax, ay), (bx, by_) =>
    k4Sub (k4Mul (k4Sub ax ox) (k4Sub by_ oy)) (k4Mul (k4Sub ay oy) (k4Sub bx ox))

-- ============================================================================
-- Section 2. Certified Linear 16-Basis Interval Enclosure into Ordered Domains
-- ============================================================================

def k4Coeffs (x : K4) : List Int :=
  [x.a.a.a.a, x.a.a.a.b, x.a.a.b.a, x.a.a.b.b,
   x.a.b.a.a, x.a.b.a.b, x.a.b.b.a, x.a.b.b.b,
   x.b.a.a.a, x.b.a.a.b, x.b.a.b.a, x.b.a.b.b,
   x.b.b.a.a, x.b.b.a.b, x.b.b.b.a, x.b.b.b.b]

def basis16Intervals : List (Int × Int) := [
  (1000000000000000000000000, 1000000000000000000000000),
  (1732050807568877293527446, 1732050807568877293527447),
  (3316624790355399849114932, 3316624790355399849114933),
  (5744562646538028659850611, 5744562646538028659850612),
  (2236067977499789696409173, 2236067977499789696409174),
  (3872983346207416885179265, 3872983346207416885179266),
  (7416198487095662948711397, 7416198487095662948711398),
  (12845232578665129020116898, 12845232578665129020116899),
  (41685020069000908761651921, 41685020069000908761651923),
  (72200572674037881101843087, 72200572674037881101843133),
  (138253570947310774374298797, 138253570947310774374298847),
  (239462209208570698495810125, 239462209208570698495810179),
  (93210538517729005990924834, 93210538517729005990924881),
  (161445388513562467514090692, 161445388513562467514090742),
  (309144382770276887096682408, 309144382770276887096682466),
  (535453777832640197688824695, 535453777832640197688824763)
]

def linearIv : List Int → List (Int × Int) → Int × Int
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | c :: cs, (blo, bhi) :: bs =>
    let (rlo, rhi) := linearIv cs bs
    if 0 ≤ c then (c * blo + rlo, c * bhi + rhi)
    else (c * bhi + rlo, c * blo + rhi)

def linDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c * v + linDot cs vs

def validBasisRealization : List (Int × Int) → List Int → Prop
  | [], [] => True
  | (blo, bhi) :: bs, v :: vs => blo ≤ v ∧ v ≤ bhi ∧ validBasisRealization bs vs
  | _, _ => False

theorem mul_le_of_nonneg_left {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ c * (b - a) := Int.mul_nonneg hc h1
  rw [Int.mul_sub] at h2
  omega

theorem mul_le_of_neg_left {c a b : Int} (hc : c < 0) (hab : a ≤ b) :
    c * b ≤ c * a := by
  have h0 : 0 ≤ -c := by omega
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ (-c) * (b - a) := Int.mul_nonneg h0 h1
  rw [Int.neg_mul, Int.mul_sub] at h2
  omega

theorem linearIv_sound (cs : List Int) (bs : List (Int × Int)) (vs : List Int)
    (hv : validBasisRealization bs vs) :
    (linearIv cs bs).1 ≤ linDot cs vs ∧ linDot cs vs ≤ (linearIv cs bs).2 := by
  induction cs generalizing bs vs with
  | nil =>
    cases bs <;> simp [linearIv, linDot]
  | cons c cs ih =>
    cases bs with
    | nil =>
      cases vs with
      | nil => simp [linearIv, linDot]
      | cons _ _ => exact False.elim hv
    | cons b bs =>
      cases vs with
      | nil => exact False.elim hv
      | cons v vs =>
        rcases b with ⟨blo, bhi⟩
        rcases hv with ⟨hlo, hhi, hrest⟩
        have ⟨ih1, ih2⟩ := ih bs vs hrest
        simp only [linearIv, linDot]
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte]
          have m1 := mul_le_of_nonneg_left hc hlo
          have m2 := mul_le_of_nonneg_left hc hhi
          omega
        · simp only [hc, ↓reduceIte]
          have hcn : c < 0 := by omega
          have m1 := mul_le_of_neg_left hcn hhi
          have m2 := mul_le_of_neg_left hcn hlo
          omega

def k4StrictlyPos (x : K4) : Bool :=
  decide (0 < (linearIv (k4Coeffs x) basis16Intervals).1)

def k4SeparatedFrom (x target : K4) : Bool :=
  let ivx := linearIv (k4Coeffs x) basis16Intervals
  let ivt := linearIv (k4Coeffs target) basis16Intervals
  decide (ivx.2 < ivt.1) || decide (ivt.2 < ivx.1)

theorem k4StrictlyPos_sound (x : K4) (vs : List Int)
    (hv : validBasisRealization basis16Intervals vs)
    (hp : k4StrictlyPos x = true) :
    0 < linDot (k4Coeffs x) vs := by
  unfold k4StrictlyPos at hp
  have hlt : 0 < (linearIv (k4Coeffs x) basis16Intervals).1 := of_decide_eq_true hp
  have hb := (linearIv_sound (k4Coeffs x) basis16Intervals vs hv).1
  omega

theorem k4SeparatedFrom_sound (x target : K4) (vs : List Int)
    (hv : validBasisRealization basis16Intervals vs)
    (hs : k4SeparatedFrom x target = true) :
    linDot (k4Coeffs x) vs ≠ linDot (k4Coeffs target) vs := by
  unfold k4SeparatedFrom at hs
  have hx := linearIv_sound (k4Coeffs x) basis16Intervals vs hv
  have ht := linearIv_sound (k4Coeffs target) basis16Intervals vs hv
  cases h1 : decide ((linearIv (k4Coeffs x) basis16Intervals).2 <
      (linearIv (k4Coeffs target) basis16Intervals).1)
  · simp only [h1, Bool.false_or] at hs
    have h2 : (linearIv (k4Coeffs target) basis16Intervals).2 <
        (linearIv (k4Coeffs x) basis16Intervals).1 := of_decide_eq_true hs
    omega
  · have h2 : (linearIv (k4Coeffs x) basis16Intervals).2 <
        (linearIv (k4Coeffs target) basis16Intervals).1 := of_decide_eq_true h1
    omega

-- ============================================================================
-- Section 3. Moser Spindle M7 Baseline (7 Vertices in K2 x K2, Scaled by 12)
-- ============================================================================

def m7Pt : Nat → Pt2
  | 0 => (⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩)
  | 1 => (⟨⟨0, -1⟩, ⟨3, 0⟩⟩, ⟨⟨3, 0⟩, ⟨0, 1⟩⟩)
  | 2 => (⟨⟨0, 1⟩, ⟨3, 0⟩⟩, ⟨⟨3, 0⟩, ⟨0, -1⟩⟩)
  | 3 => (⟨⟨0, 0⟩, ⟨6, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩⟩)
  | 4 => (⟨⟨0, 1⟩, ⟨3, 0⟩⟩, ⟨⟨-3, 0⟩, ⟨0, 1⟩⟩)
  | 5 => (⟨⟨0, -1⟩, ⟨3, 0⟩⟩, ⟨⟨-3, 0⟩, ⟨0, -1⟩⟩)
  | _ => (⟨⟨0, 0⟩, ⟨6, 0⟩⟩, ⟨⟨-6, 0⟩, ⟨0, 0⟩⟩)

def m7Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]

def m7CheckDistinct : Bool :=
  (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      if i < j then decide (m7Pt i ≠ m7Pt j) else true

def m7CheckUnitEdges : Bool :=
  m7Edges.all fun e => decide (sqDist2 (m7Pt e.1) (m7Pt e.2) = k2OfInt 144)

def popcount7 (m : Nat) : Nat :=
  ((List.range 7).filter (fun i => m.testBit i)).length

def m7IsIndep (m : Nat) : Bool :=
  m7Edges.all fun e => !(m.testBit e.1 && m.testBit e.2)

def m7AlphaAtMost2 : Bool :=
  (List.range 128).all fun m =>
    if m7IsIndep m then decide (popcount7 m ≤ 2) else true

theorem m7_verified :
    m7CheckDistinct = true ∧ m7CheckUnitEdges = true ∧ m7AlphaAtMost2 = true := by
  decide +kernel


-- ============================================================================
-- Section 4. Pure-Bool K4 Equality & O(log V) Ducz-Varga 29-Vertex Graph G29
-- ============================================================================

def intListBeq : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && intListBeq as bs
  | _, _ => false

theorem intListBeq_eq_true (xs ys : List Int) : intListBeq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [intListBeq]
    | cons _ _ => simp [intListBeq]
  | cons a as ih =>
    cases ys with
    | nil => simp [intListBeq]
    | cons b bs =>
      simp only [intListBeq, Bool.and_eq_true, beq_iff_eq, ih bs]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; injection h with h1 h2; exact ⟨h1, h2⟩

def k4Beq (x y : K4) : Bool :=
  intListBeq (k4Coeffs x) (k4Coeffs y)

theorem k4Coeffs_inj {x y : K4} (h : k4Coeffs x = k4Coeffs y) : x = y := by
  rcases x with ⟨⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩, ⟨⟨⟨x8, x9⟩, ⟨x10, x11⟩⟩, ⟨⟨x12, x13⟩, ⟨x14, x15⟩⟩⟩⟩
  rcases y with ⟨⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩, ⟨⟨⟨y8, y9⟩, ⟨y10, y11⟩⟩, ⟨⟨y12, y13⟩, ⟨y14, y15⟩⟩⟩⟩
  simp [k4Coeffs] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem k4Beq_iff (x y : K4) : k4Beq x y = true ↔ x = y := by
  unfold k4Beq
  rw [intListBeq_eq_true]
  exact ⟨k4Coeffs_inj, fun h => by subst h; rfl⟩

def g29PtsList : List Pt4 := [
  (⟨⟨⟨⟨1600, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨(-72), 0⟩, ⟨0, (-8)⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 728⟩, ⟨8, 0⟩⟩, ⟨⟨0, 64⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1888, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 544⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1792, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 768⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2048, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨64, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1696, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2176, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1648, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 1⟩, ⟨(-3), 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 632⟩, ⟨56, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨9, 0⟩, ⟨0, (-1)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1504, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨32, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1600, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1952, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 480⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1856, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨256, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1952, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 928⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1728, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 768⟩, ⟨192, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1824, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨96, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1888, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 928⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2112, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨192, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2272, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 864⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2144, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2144, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1984, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1984, 0⟩, ⟨0, (-128)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 832⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1888, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 864⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1664, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨256, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1984, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨320, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1760, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2080, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1760, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨2080, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩),
  (⟨⟨⟨⟨1920, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨192, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)
]


def g29Pt (i : Nat) : Pt4 :=
  if Nat.blt i 29 then (if Nat.ble 14 i then (if Nat.ble 21 i then (if Nat.ble 25 i then (if Nat.ble 27 i then (if Nat.ble 28 i then (⟨⟨⟨⟨1920, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨192, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨2080, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (if Nat.ble 26 i then (⟨⟨⟨⟨1760, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨2080, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩))) else (if Nat.ble 23 i then (if Nat.ble 24 i then (⟨⟨⟨⟨1760, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1984, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨320, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (if Nat.ble 22 i then (⟨⟨⟨⟨1664, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨256, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1888, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 864⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)))) else (if Nat.ble 17 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (⟨⟨⟨⟨1984, 0⟩, ⟨0, (-128)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 832⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1984, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (if Nat.ble 18 i then (⟨⟨⟨⟨2144, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨2144, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩))) else (if Nat.ble 15 i then (if Nat.ble 16 i then (⟨⟨⟨⟨2272, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 864⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨2112, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨192, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (⟨⟨⟨⟨1888, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 928⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)))) else (if Nat.ble 7 i then (if Nat.ble 10 i then (if Nat.ble 12 i then (if Nat.ble 13 i then (⟨⟨⟨⟨1824, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨96, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1728, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 768⟩, ⟨192, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (if Nat.ble 11 i then (⟨⟨⟨⟨1952, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 928⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1856, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨256, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩))) else (if Nat.ble 8 i then (if Nat.ble 9 i then (⟨⟨⟨⟨1952, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 480⟩, ⟨160, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1600, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (⟨⟨⟨⟨1504, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 736⟩, ⟨32, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩))) else (if Nat.ble 3 i then (if Nat.ble 5 i then (if Nat.ble 6 i then (⟨⟨⟨⟨1648, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 1⟩, ⟨(-3), 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 632⟩, ⟨56, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨9, 0⟩, ⟨0, (-1)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨2176, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 704⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (if Nat.ble 4 i then (⟨⟨⟨⟨1696, 0⟩, ⟨0, (-96)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 672⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨2048, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 896⟩, ⟨64, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩))) else (if Nat.ble 1 i then (if Nat.ble 2 i then (⟨⟨⟨⟨1792, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 768⟩, ⟨128, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩) else (⟨⟨⟨⟨1888, 0⟩, ⟨0, (-32)⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 544⟩, ⟨224, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩)) else (⟨⟨⟨⟨1600, 0⟩, ⟨0, (-64)⟩⟩, ⟨⟨(-72), 0⟩, ⟨0, (-8)⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩, ⟨⟨⟨⟨0, 728⟩, ⟨8, 0⟩⟩, ⟨⟨0, 64⟩, ⟨0, 0⟩⟩⟩, ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩⟩))))) else (k4Zero, k4Zero)

def g29Adj (i : Nat) : Nat :=
  if Nat.blt i 29 then (if Nat.ble 14 i then (if Nat.ble 21 i then (if Nat.ble 25 i then (if Nat.ble 27 i then (if Nat.ble 28 i then 201359616 else 377503778) else (if Nat.ble 26 i then 423758080 else 161546288)) else (if Nat.ble 23 i then (if Nat.ble 24 i then 105120256 else 171966464) else (if Nat.ble 22 i then 92275712 else 35209232))) else (if Nat.ble 17 i then (if Nat.ble 19 i then (if Nat.ble 20 i then 2883584 else 3301664) else (if Nat.ble 18 i then 17957376 else 67905536)) else (if Nat.ble 15 i then (if Nat.ble 16 i then 35684352 else 268500992) else 136843264))) else (if Nat.ble 7 i then (if Nat.ble 10 i then (if Nat.ble 12 i then (if Nat.ble 13 i then 659584 else 24576) else (if Nat.ble 11 i then 67240972 else 4196352)) else (if Nat.ble 8 i then (if Nat.ble 9 i then 17039360 else 336068608) else 8257)) else (if Nat.ble 3 i then (if Nat.ble 5 i then (if Nat.ble 6 i then 128 else 168296448) else (if Nat.ble 4 i then 35651584 else 2048)) else (if Nat.ble 1 i then (if Nat.ble 2 i then 2048 else 134217728) else 128)))) else 0

def g29Color (i : Nat) : Nat :=
  if Nat.blt i 29 then (if Nat.ble 14 i then (if Nat.ble 21 i then (if Nat.ble 25 i then (if Nat.ble 27 i then (if Nat.ble 28 i then 2 else 1) else (if Nat.ble 26 i then 0 else 2)) else (if Nat.ble 23 i then (if Nat.ble 24 i then 1 else 0) else (if Nat.ble 22 i then 2 else 1))) else (if Nat.ble 17 i then (if Nat.ble 19 i then (if Nat.ble 20 i then 0 else 2) else (if Nat.ble 18 i then 2 else 1)) else (if Nat.ble 15 i then (if Nat.ble 16 i then 0 else 1) else 0))) else (if Nat.ble 7 i then (if Nat.ble 10 i then (if Nat.ble 12 i then (if Nat.ble 13 i then 0 else 1) else (if Nat.ble 11 i then 2 else 0)) else (if Nat.ble 8 i then (if Nat.ble 9 i then 0 else 1) else 1)) else (if Nat.ble 3 i then (if Nat.ble 5 i then (if Nat.ble 6 i then 0 else 0) else (if Nat.ble 4 i then 0 else 0)) else (if Nat.ble 1 i then (if Nat.ble 2 i then 0 else 0) else 0)))) else 0

def g29Edges : List (Nat × Nat) := [(0, 7), (1, 27), (2, 11), (3, 11), (4, 21), (4, 25), (5, 19), (5, 25), (5, 27), (6, 7), (7, 13), (8, 19), (8, 26), (8, 28), (9, 18), (9, 24), (10, 11), (10, 22), (11, 17), (11, 26), (12, 13), (12, 14), (13, 17), (13, 19), (14, 19), (14, 21), (14, 27), (15, 16), (15, 28), (16, 21), (16, 25), (17, 18), (17, 19), (17, 26), (18, 20), (18, 24), (19, 20), (19, 21), (20, 21), (21, 25), (22, 23), (22, 24), (22, 26), (23, 25), (23, 27), (24, 25), (24, 26), (25, 27), (26, 27), (26, 28), (27, 28)]

def g29NonEdges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 28), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2, 24), (2, 25), (2, 26), (2, 27), (2, 28), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3, 17), (3, 18), (3, 19), (3, 20), (3, 21), (3, 22), (3, 23), (3, 24), (3, 25), (3, 26), (3, 27), (3, 28), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4, 20), (4, 22), (4, 23), (4, 24), (4, 26), (4, 27), (4, 28), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (5, 26), (5, 28), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (6, 17), (6, 18), (6, 19), (6, 20), (6, 21), (6, 22), (6, 23), (6, 24), (6, 25), (6, 26), (6, 27), (6, 28), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (7, 14), (7, 15), (7, 16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 21), (7, 22), (7, 23), (7, 24), (7, 25), (7, 26), (7, 27), (7, 28), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 14), (8, 15), (8, 16), (8, 17), (8, 18), (8, 20), (8, 21), (8, 22), (8, 23), (8, 24), (8, 25), (8, 27), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9, 19), (9, 20), (9, 21), (9, 22), (9, 23), (9, 25), (9, 26), (9, 27), (9, 28), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10, 18), (10, 19), (10, 20), (10, 21), (10, 23), (10, 24), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23), (11, 24), (11, 25), (11, 27), (11, 28), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12, 28), (13, 14), (13, 15), (13, 16), (13, 18), (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13, 26), (13, 27), (13, 28), (14, 15), (14, 16), (14, 17), (14, 18), (14, 20), (14, 22), (14, 23), (14, 24), (14, 25), (14, 26), (14, 28), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21), (15, 22), (15, 23), (15, 24), (15, 25), (15, 26), (15, 27), (16, 17), (16, 18), (16, 19), (16, 20), (16, 22), (16, 23), (16, 24), (16, 26), (16, 27), (16, 28), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (17, 25), (17, 27), (17, 28), (18, 19), (18, 21), (18, 22), (18, 23), (18, 25), (18, 26), (18, 27), (18, 28), (19, 22), (19, 23), (19, 24), (19, 25), (19, 26), (19, 27), (19, 28), (20, 22), (20, 23), (20, 24), (20, 25), (20, 26), (20, 27), (20, 28), (21, 22), (21, 23), (21, 24), (21, 26), (21, 27), (21, 28), (22, 25), (22, 27), (22, 28), (23, 24), (23, 26), (23, 28), (24, 27), (24, 28), (25, 26), (25, 28)]

def allListPairsPos : List Pt4 → Bool
  | [] => true
  | p :: ps => ps.all (fun q => k4StrictlyPos (sqDist4 p q)) && allListPairsPos ps

def g29Check51Edges : Bool :=
  g29Edges.all fun e =>
    Nat.blt e.1 29 && Nat.blt e.2 29 &&
    k4Beq (sqDist4 (g29Pt e.1) (g29Pt e.2)) (k4OfInt 147456) &&
    (g29Adj e.1).testBit e.2 && (g29Adj e.2).testBit e.1

def g29Check355NonEdges : Bool :=
  g29NonEdges.all fun e =>
    k4SeparatedFrom (sqDist4 (g29Pt e.1) (g29Pt e.2)) (k4OfInt 147456) &&
    !(g29Adj e.1).testBit e.2 && !(g29Adj e.2).testBit e.1

def g29Check3Coloring : Bool :=
  ((List.range 29).all fun v => Nat.blt (g29Color v) 3) &&
  (g29Edges.all fun e => !(Nat.beq (g29Color e.1) (g29Color e.2)))

def g29Indep15Mask : Nat := 9607039

def g29CheckIndep15 : Bool :=
  Nat.beq (((List.range 29).filter (fun v => g29Indep15Mask.testBit v)).length) 15 &&
  (g29Edges.all fun e => !(g29Indep15Mask.testBit e.1 && g29Indep15Mask.testBit e.2))

set_option maxHeartbeats 0 in
def g29GeomAudit : PLift (
    allListPairsPos g29PtsList = true ∧
    g29Check51Edges = true ∧
    g29Check355NonEdges = true ∧
    g29Check3Coloring = true ∧
    g29CheckIndep15 = true) := ⟨by decide +kernel⟩

theorem g29_geometry_verified :
    allListPairsPos g29PtsList = true ∧
    g29Check51Edges = true ∧
    g29Check355NonEdges = true ∧
    g29Check3Coloring = true ∧
    g29CheckIndep15 = true := g29GeomAudit.down

-- ============================================================================
-- Section 5. Kernel Audit of All 122 Planar Euclidean Congruence Motions of G29
-- ============================================================================

abbrev Motion := Bool × (Nat × Nat) × (Nat × Nat) × List (Nat × Nat)

def checkMotionAnchorIsometry (m : Motion) : Bool :=
  let (refl, (s0, s1), (d0, d1), pairs) := m
  !(Nat.beq s0 s1) &&
  k4StrictlyPos (sqDist4 (g29Pt s0) (g29Pt s1)) &&
  k4Beq (sqDist4 (g29Pt s0) (g29Pt s1)) (sqDist4 (g29Pt d0) (g29Pt d1)) &&
  pairs.all (fun p =>
    Nat.blt p.1 29 && Nat.blt p.2 29 &&
    k4Beq (sqDist4 (g29Pt s0) (g29Pt p.1)) (sqDist4 (g29Pt d0) (g29Pt p.2)) &&
    k4Beq (sqDist4 (g29Pt s1) (g29Pt p.1)) (sqDist4 (g29Pt d1) (g29Pt p.2)) &&
    (let cSrc := cross4 (g29Pt s0) (g29Pt s1) (g29Pt p.1)
     let cDst := cross4 (g29Pt d0) (g29Pt d1) (g29Pt p.2)
     if refl then k4Beq (k4Add cSrc cDst) k4Zero else k4Beq cSrc cDst)) &&
  pairs.all (fun p => pairs.all (fun q =>
    if Nat.beq p.1 q.1 then Nat.beq p.2 q.2 else !(Nat.beq p.2 q.2)))

-- Algebraic 2D anchor determination identity over Int:
-- For non-zero anchor vector u = (ux, uy), dot products (v·u) and cross products (u×v)
-- determine squared distance |v - w|^2 * |u|^2 = ((v-w)·u)^2 + (u×(v-w))^2.
theorem planar_anchor_sqdist_identity (ux uy dx dy : Int) :
    (dx * dx + dy * dy) * (ux * ux + uy * uy) =
      (dx * ux + dy * uy) * (dx * ux + dy * uy) +
      (ux * dy - uy * dx) * (ux * dy - uy * dx) := by
  grind

def g29Motions122 : List Motion := [
  (false, (2, 17), (23, 10), [(1, 16), (2, 23), (4, 5), (5, 14), (8, 1), (10, 24), (11, 22), (14, 4), (15, 28), (16, 8), (17, 10), (18, 11), (20, 2), (22, 18), (23, 20), (24, 17), (25, 19), (27, 21)]),
  (true, (2, 12), (4, 22), [(2, 4), (3, 20), (4, 2), (7, 9), (8, 15), (9, 7), (10, 14), (11, 21), (12, 22), (13, 24), (14, 10), (15, 8), (20, 3), (21, 11), (22, 12), (24, 13), (28, 28)]),
  (true, (2, 12), (18, 25), [(1, 1), (2, 18), (3, 3), (5, 13), (10, 10), (12, 25), (13, 5), (14, 21), (15, 26), (18, 2), (19, 19), (21, 14), (25, 12), (26, 15), (28, 28)]),
  (true, (2, 26), (3, 19), [(1, 15), (2, 3), (4, 10), (5, 2), (15, 26), (17, 13), (18, 12), (22, 21), (23, 4), (24, 14), (26, 19), (28, 8)]),
  (true, (12, 13), (3, 11), [(3, 12), (5, 27), (8, 8), (11, 13), (12, 3), (13, 11), (15, 15), (17, 17), (19, 26), (20, 22), (21, 24), (22, 20), (24, 21), (25, 25), (26, 19), (27, 5)]),
  (true, (2, 12), (14, 11), [(2, 14), (3, 23), (4, 20), (10, 5), (11, 27), (12, 11), (13, 10), (14, 17), (15, 16), (21, 18), (26, 28), (28, 15)]),
  (true, (2, 7), (8, 7), [(1, 20), (2, 8), (4, 5), (5, 4), (7, 7), (8, 2), (14, 14), (16, 23), (20, 1), (21, 27), (23, 16), (25, 25), (27, 21)]),
  (false, (2, 26), (3, 19), [(1, 26), (2, 3), (4, 10), (5, 18), (9, 4), (15, 15), (17, 5), (18, 25), (22, 14), (24, 21), (26, 19), (27, 17)]),
  (true, (2, 13), (22, 4), [(1, 8), (2, 22), (10, 17), (13, 4), (14, 27), (17, 21), (18, 20), (19, 25), (21, 5), (22, 13), (27, 28), (28, 15)]),
  (true, (2, 13), (2, 26), [(1, 3), (2, 2), (3, 1), (5, 15), (9, 20), (13, 26), (15, 5), (17, 17), (18, 18), (20, 9), (26, 13)]),
  (true, (2, 12), (11, 19), [(1, 16), (2, 11), (10, 24), (11, 26), (12, 19), (13, 14), (17, 27), (18, 23), (21, 4), (26, 28), (27, 15)]),
  (true, (2, 12), (2, 13), [(1, 15), (2, 2), (4, 4), (9, 23), (12, 13), (13, 12), (15, 1), (22, 24), (23, 9), (24, 22), (26, 26)]),
  (true, (2, 1), (1, 2), [(1, 2), (2, 1), (4, 14), (5, 5), (8, 23), (14, 4), (16, 20), (19, 25), (20, 16), (21, 21), (23, 8), (25, 19)]),
  (true, (2, 12), (12, 2), [(1, 19), (2, 12), (12, 2), (15, 15), (17, 27), (18, 25), (19, 1), (24, 24), (25, 18), (26, 26), (27, 17)]),
  (false, (26, 17), (16, 21), [(3, 23), (5, 10), (10, 5), (11, 25), (14, 18), (15, 28), (16, 26), (17, 21), (18, 14), (21, 17), (23, 3), (25, 11), (26, 16), (28, 15)]),
  (false, (2, 12), (2, 26), [(1, 5), (2, 2), (8, 7), (12, 26), (14, 8), (15, 3), (23, 20), (26, 13), (27, 19)]),
  (false, (2, 13), (12, 2), [(1, 15), (2, 12), (13, 2), (15, 19), (17, 11), (18, 3), (22, 24), (26, 26), (27, 28), (28, 8)]),
  (false, (2, 17), (1, 15), [(2, 1), (3, 13), (5, 5), (14, 4), (15, 18), (16, 20), (17, 15), (27, 25), (28, 24)]),
  (false, (2, 11), (7, 13), [(2, 7), (8, 8), (10, 12), (11, 13), (14, 2), (16, 1), (20, 4), (28, 26)]),
  (true, (2, 13), (3, 19), [(2, 3), (3, 26), (5, 15), (13, 19), (15, 18), (16, 9), (17, 5), (18, 25), (20, 4)]),
  (true, (2, 12), (17, 15), [(2, 17), (8, 14), (10, 22), (11, 26), (12, 15), (19, 12), (22, 23), (26, 27), (27, 1)]),
  (false, (2, 12), (4, 24), [(1, 8), (2, 4), (4, 2), (7, 23), (8, 1), (12, 24), (13, 22), (22, 13), (23, 7), (24, 12)]),
  (true, (2, 12), (17, 5), [(2, 17), (7, 14), (10, 9), (12, 5), (13, 27), (19, 1), (26, 15)]),
  (false, (2, 7), (4, 1), [(1, 20), (2, 4), (5, 8), (7, 1), (9, 3), (20, 7), (26, 24)]),
  (true, (2, 7), (1, 23), [(2, 1), (5, 2), (7, 23), (8, 4), (16, 7), (20, 8)]),
  (false, (2, 12), (5, 17), [(1, 1), (2, 5), (4, 23), (7, 20), (8, 16), (12, 17), (13, 18), (26, 15)]),
  (true, (2, 12), (15, 25), [(2, 15), (3, 12), (8, 10), (12, 25), (13, 27), (14, 4), (17, 1), (28, 22)]),
  (true, (2, 13), (18, 15), [(2, 18), (3, 26), (5, 1), (8, 21), (11, 24), (13, 15), (24, 23), (26, 25), (28, 4)]),
  (true, (2, 13), (11, 28), [(2, 11), (5, 16), (11, 17), (13, 28), (19, 15), (24, 20), (26, 19), (28, 5)]),
  (true, (12, 13), (23, 25), [(9, 13), (12, 23), (13, 25), (15, 28), (17, 21), (18, 19), (19, 16), (24, 17), (25, 11), (27, 10)]),
  (false, (12, 11), (13, 5), [(4, 22), (5, 9), (10, 27), (11, 5), (12, 13), (14, 17), (19, 18), (24, 4), (28, 15)]),
  (true, (2, 12), (5, 15), [(2, 5), (10, 14), (11, 19), (12, 15), (14, 28), (15, 2), (17, 13), (26, 17), (27, 26), (28, 11)]),
  (true, (2, 13), (25, 15), [(2, 25), (3, 19), (5, 26), (11, 21), (13, 15), (18, 12), (19, 28), (27, 22), (28, 10)]),
  (true, (2, 26), (4, 24), [(2, 4), (8, 9), (10, 5), (11, 25), (14, 15), (15, 20), (23, 3), (26, 24), (28, 18)]),
  (true, (2, 17), (1, 26), [(2, 1), (3, 5), (5, 13), (11, 27), (15, 2), (17, 26), (19, 17), (27, 12)]),
  (false, (2, 11), (8, 28), [(2, 8), (5, 4), (11, 28), (14, 14), (15, 22), (16, 23), (19, 21), (28, 10)]),
  (false, (2, 11), (5, 27), [(2, 5), (3, 1), (4, 8), (9, 7), (10, 14), (11, 27), (15, 2)]),
  (true, (2, 12), (10, 14), [(2, 10), (4, 3), (7, 4), (8, 15), (12, 14), (13, 21), (19, 16), (26, 28)]),
  (true, (2, 14), (7, 8), [(2, 7), (8, 2), (14, 8), (16, 20), (20, 5), (21, 19)]),
  (false, (2, 13), (3, 19), [(2, 3), (3, 15), (5, 26), (13, 19), (15, 2), (17, 13), (18, 12), (19, 17)]),
  (false, (13, 5), (23, 10), [(4, 18), (5, 10), (13, 23), (15, 21), (18, 28), (19, 22), (20, 26), (21, 24), (24, 15), (28, 4)]),
  (false, (2, 1), (1, 18), [(1, 18), (2, 1), (4, 21), (5, 13), (19, 12), (21, 14), (25, 19), (27, 17)]),
  (true, (2, 12), (24, 4), [(2, 24), (7, 5), (8, 28), (12, 4), (19, 8), (24, 12)]),
  (true, (12, 1), (12, 28), [(1, 28), (4, 24), (5, 23), (12, 12), (23, 5), (24, 4), (25, 25), (27, 27), (28, 1)]),
  (true, (2, 13), (25, 18), [(1, 26), (2, 25), (11, 16), (13, 18), (15, 19), (18, 3), (26, 15), (27, 28)]),
  (true, (2, 13), (13, 26), [(1, 18), (2, 13), (5, 1), (13, 26), (24, 4)]),
  (true, (2, 13), (14, 28), [(2, 14), (3, 16), (8, 17), (13, 28), (24, 3), (26, 11)]),
  (false, (12, 26), (2, 13), [(4, 24), (10, 28), (12, 2), (14, 11), (15, 5), (19, 3), (25, 18), (26, 13), (27, 17), (28, 19)]),
  (true, (13, 26), (18, 25), [(8, 16), (13, 18), (17, 24), (18, 26), (20, 11), (21, 10), (22, 23), (24, 27), (26, 25), (27, 4), (28, 21)]),
  (true, (12, 26), (12, 26), [(3, 25), (11, 27), (12, 12), (15, 19), (17, 28), (19, 15), (25, 3), (26, 26), (27, 11), (28, 17)]),
  (false, (13, 11), (1, 22), [(3, 26), (5, 15), (11, 22), (13, 1), (15, 25), (18, 18), (24, 9), (28, 4)]),
  (false, (2, 17), (1, 26), [(1, 5), (2, 1), (5, 2), (15, 13), (16, 7), (17, 26)]),
  (false, (12, 13), (26, 24), [(8, 21), (11, 15), (12, 26), (13, 24), (14, 27), (19, 25), (21, 23), (27, 1)]),
  (false, (12, 27), (20, 24), [(4, 10), (10, 15), (12, 20), (14, 18), (15, 4), (22, 28), (23, 26), (25, 22), (27, 24), (28, 25)]),
  (false, (2, 13), (25, 15), [(2, 25), (3, 26), (5, 19), (11, 24), (13, 15), (18, 3), (26, 18), (27, 20)]),
  (false, (12, 17), (1, 17), [(10, 24), (11, 26), (12, 1), (15, 5), (17, 17), (19, 13), (22, 9), (27, 15)]),
  (true, (2, 13), (12, 26), [(2, 12), (3, 15), (5, 19), (13, 26), (17, 11), (18, 3), (19, 17), (26, 2)]),
  (true, (2, 17), (1, 15), [(1, 13), (2, 1), (5, 18), (15, 5), (17, 15), (27, 17)]),
  (false, (2, 12), (19, 11), [(2, 19), (5, 25), (12, 11), (17, 15), (19, 16), (25, 23), (26, 28), (27, 27)]),
  (false, (12, 13), (25, 23), [(1, 28), (12, 25), (13, 23), (17, 22), (22, 17), (23, 13), (25, 12), (28, 1)]),
  (false, (2, 12), (12, 26), [(2, 12), (10, 7), (12, 26), (26, 2)]),
  (true, (2, 12), (12, 26), [(2, 12), (12, 26), (22, 4), (27, 1)]),
  (true, (2, 14), (7, 2), [(2, 7), (14, 2), (16, 1), (23, 5)]),
  (true, (2, 3), (13, 1), [(2, 13), (3, 1), (10, 21), (15, 18)]),
  (false, (2, 13), (26, 13), [(1, 18), (2, 26), (5, 3), (11, 8), (13, 13), (17, 19)]),
  (true, (12, 26), (22, 4), [(10, 15), (12, 22), (21, 18), (23, 19), (25, 20), (26, 4), (27, 21), (28, 25)]),
  (false, (26, 11), (27, 14), [(4, 18), (8, 26), (10, 21), (11, 14), (14, 10), (19, 11), (20, 3), (22, 25), (24, 5), (26, 27), (28, 28)]),
  (false, (26, 17), (25, 4), [(4, 17), (5, 22), (9, 14), (14, 9), (17, 4), (22, 5), (24, 27), (25, 26), (26, 25), (27, 24)]),
  (false, (2, 12), (28, 11), [(2, 28), (3, 23), (11, 27), (12, 11), (13, 10), (26, 14), (27, 12)]),
  (false, (2, 11), (14, 21), [(2, 14), (3, 16), (4, 1), (10, 4), (11, 21), (15, 23)]),
  (true, (2, 7), (5, 28), [(2, 5), (3, 1), (7, 28), (8, 24), (13, 15), (26, 18), (28, 9)]),
  (false, (13, 26), (2, 12), [(4, 22), (5, 17), (13, 2), (15, 27), (18, 15), (19, 11), (21, 10), (26, 12), (28, 14)]),
  (false, (1, 5), (23, 14), [(1, 23), (4, 4), (5, 14), (9, 15), (15, 10), (18, 28), (20, 8), (25, 21)]),
  (false, (2, 12), (15, 5), [(2, 15), (5, 12), (12, 5), (13, 27), (15, 2), (17, 26), (26, 17), (27, 13)]),
  (true, (12, 26), (11, 14), [(11, 12), (12, 11), (14, 26), (21, 22), (22, 21), (23, 25), (25, 23), (26, 14), (27, 27)]),
  (false, (12, 17), (16, 10), [(10, 17), (12, 16), (14, 15), (15, 14), (16, 12), (17, 10), (27, 28), (28, 27)]),
  (true, (13, 26), (14, 11), [(8, 26), (13, 14), (18, 16), (19, 27), (20, 25), (21, 5), (22, 3), (26, 11), (28, 17)]),
  (false, (2, 1), (8, 22), [(1, 22), (2, 8), (4, 27), (21, 5), (25, 25), (27, 24)]),
  (false, (12, 27), (3, 5), [(4, 21), (12, 3), (15, 18), (21, 16), (22, 28), (23, 27), (25, 25), (27, 5)]),
  (true, (2, 12), (17, 27), [(2, 17), (11, 11), (12, 27), (14, 14), (17, 2), (27, 12)]),
  (false, (2, 12), (14, 28), [(2, 14), (8, 2), (12, 28), (14, 8), (22, 3), (26, 11)]),
  (false, (2, 12), (22, 4), [(2, 22), (12, 4), (15, 8), (24, 13)]),
  (true, (2, 11), (22, 10), [(2, 22), (5, 8), (8, 27), (11, 10), (19, 28), (24, 2), (28, 14)]),
  (false, (2, 7), (21, 27), [(2, 21), (7, 27), (13, 28), (19, 8), (24, 3)]),
  (false, (2, 13), (21, 10), [(2, 21), (8, 27), (10, 13), (13, 10), (21, 2), (26, 28), (27, 8), (28, 26)]),
  (true, (12, 26), (4, 24), [(4, 13), (8, 18), (10, 28), (12, 4), (14, 21), (19, 20), (21, 19), (22, 26), (26, 24)]),
  (false, (13, 11), (16, 18), [(5, 28), (11, 18), (13, 16), (15, 19), (16, 13), (18, 11), (19, 15), (28, 5)]),
  (false, (1, 5), (20, 4), [(1, 20), (4, 5), (5, 4), (9, 28), (15, 24), (20, 1), (24, 15), (28, 9)]),
  (true, (3, 5), (3, 5), [(3, 3), (5, 5), (15, 18), (16, 24), (18, 15), (20, 28), (24, 16), (25, 25), (28, 20)]),
  (true, (2, 27), (2, 19), [(2, 2), (5, 5), (14, 14), (16, 16), (19, 27), (27, 19)]),
  (true, (2, 11), (12, 13), [(2, 12), (3, 19), (10, 7), (11, 13)]),
  (false, (2, 12), (27, 15), [(2, 27), (11, 26), (12, 15), (17, 11), (19, 2), (26, 17), (27, 19), (28, 13)]),
  (false, (2, 3), (3, 18), [(2, 3), (3, 18), (15, 26), (16, 22)]),
  (false, (2, 12), (10, 21), [(2, 10), (4, 3), (8, 26), (12, 21), (13, 14), (26, 28), (28, 8)]),
  (true, (12, 13), (20, 19), [(1, 25), (5, 26), (12, 20), (13, 19), (19, 8), (24, 10), (25, 22), (27, 24)]),
  (true, (7, 13), (11, 17), [(7, 11), (13, 17), (21, 9), (24, 25), (26, 5)]),
  (true, (26, 17), (16, 15), [(3, 11), (5, 27), (16, 22), (17, 15), (19, 28), (25, 23), (26, 16), (27, 25), (28, 21)]),
  (true, (15, 10), (2, 7), [(4, 8), (9, 14), (10, 7), (15, 2), (18, 12), (25, 26)]),
  (false, (2, 12), (2, 13), [(2, 2), (12, 13), (14, 7)]),
  (false, (2, 4), (2, 21), [(2, 2), (4, 21)]),
  (false, (17, 1), (18, 19), [(1, 19), (5, 25), (9, 10), (15, 15), (17, 18), (25, 27), (27, 5)]),
  (false, (2, 25), (12, 18), [(2, 12), (16, 20), (25, 18)]),
  (true, (2, 5), (26, 3), [(2, 26), (5, 3), (8, 10)]),
  (false, (2, 12), (17, 5), [(2, 17), (11, 13), (12, 5), (27, 3)]),
  (false, (2, 12), (17, 15), [(2, 17), (10, 20), (11, 19), (12, 15), (19, 3), (26, 5)]),
  (true, (13, 1), (3, 18), [(1, 18), (4, 21), (5, 13), (9, 27), (13, 3), (18, 26), (24, 28)]),
  (true, (2, 27), (27, 2), [(2, 27), (8, 21), (19, 19), (21, 8), (27, 2)]),
  (true, (2, 7), (5, 20), [(1, 1), (2, 5), (5, 2), (7, 20), (20, 7)]),
  (false, (2, 14), (5, 28), [(2, 5), (8, 24), (14, 28), (19, 26), (21, 8)]),
  (false, (2, 27), (28, 22), [(2, 28), (5, 23), (8, 5), (14, 24), (19, 25), (27, 22)]),
  (false, (2, 11), (22, 26), [(2, 22), (10, 17), (11, 26), (16, 3)]),
  (true, (2, 11), (20, 19), [(2, 20), (10, 17), (11, 19), (16, 12)]),
  (true, (12, 26), (14, 10), [(8, 22), (10, 15), (12, 14), (14, 27), (19, 23), (21, 25), (26, 10)]),
  (false, (7, 17), (6, 25), [(7, 6), (17, 25)]),
  (true, (7, 1), (3, 9), [(1, 9), (3, 7), (4, 4), (7, 3), (9, 1)]),
  (false, (13, 26), (25, 18), [(9, 11), (11, 9), (13, 25), (17, 24), (18, 26), (24, 17), (25, 13), (26, 18)]),
  (false, (13, 3), (16, 28), [(3, 28), (8, 18), (13, 16), (20, 3), (28, 20)]),
  (false, (26, 17), (18, 9), [(4, 27), (9, 22), (17, 9), (22, 17), (25, 1), (26, 18)]),
  (false, (17, 8), (0, 3), [(8, 3), (17, 0)]),
  (true, (17, 19), (9, 18), [(17, 9), (19, 18), (20, 17), (25, 1), (28, 25)]),
  (true, (11, 3), (19, 14), [(3, 14), (10, 20), (11, 19), (15, 16), (16, 25), (19, 28)]),
  (false, (27, 5), (19, 21), [(5, 21), (15, 28), (16, 27), (18, 10), (19, 16), (25, 14), (27, 19)])
]


def checkAll122Motions : Bool :=
  Nat.beq g29Motions122.length 122 &&
  g29Motions122.all checkMotionAnchorIsometry

set_option maxHeartbeats 0 in
def motions122Audit : PLift (checkAll122Motions = true) := ⟨by decide +kernel⟩

theorem g29_122_motions_verified : checkAll122Motions = true := motions122Audit.down

-- ============================================================================
-- Section 6. Dual LP Ratio Constants (D = 244,179, N = 976,737, 4*D < N)
--            & UnitDistancePacked Certificate -> Finite Folner Blowup Deduction
-- ============================================================================

def dualD : Nat := 244179
def dualN : Nat := 976737

theorem dual_ratio_strict_quarter : 0 < dualD ∧ 4 * dualD < dualN ∧ dualN - 4 * dualD = 21 := by
  decide

abbrev CertRow := Int × Nat × Nat

def rowsScore (I : Nat) : List CertRow → Int
  | [] => 0
  | (w, sm, tm) :: rs =>
    let v1 : Int := if UnitDistancePacked.submask sm I then w else 0
    let v2 : Int := if UnitDistancePacked.submask tm I then w else 0
    (v1 - v2) + rowsScore I rs

def certRowsToTerms (rows : List CertRow) : UnitDistancePacked.Terms :=
  (0, (dualD : Int)) :: (1, -(dualN : Int)) ::
    rows.flatMap (fun (w, sm, tm) => [(sm, w), (tm, -w)])

theorem score_certRows_flatMap (I : Nat) (rows : List CertRow) :
    UnitDistancePacked.score I (rows.flatMap (fun (w, sm, tm) => [(sm, w), (tm, -w)])) =
      rowsScore I rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨w, sm, tm⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      UnitDistancePacked.score, List.map_cons, intListSum_cons] at ih ⊢
    rw [ih]
    by_cases h1 : UnitDistancePacked.submask sm I <;>
      by_cases h2 : UnitDistancePacked.submask tm I <;>
      simp [rowsScore, h1, h2] <;> omega

theorem submask_zero_eq (I : Nat) : UnitDistancePacked.submask 0 I :=
  (UnitDistancePacked.submask_iff 0 I).2 (fun j hj => by rw [Nat.zero_testBit] at hj; cases hj)

theorem submask_one_iff (I : Nat) : UnitDistancePacked.submask 1 I ↔ I.testBit 0 = true := by
  rw [UnitDistancePacked.submask_iff]
  constructor
  · intro h
    exact h 0 rfl
  · intro h j hj
    cases j with
    | zero => exact h
    | succ k =>
      have h1k : (1 : Nat).testBit (k + 1) = false := by
        apply Nat.testBit_lt_two_pow
        have hp : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [h1k] at hj
      cases hj

theorem g29_dual_lp_from_packed
    (rows : List CertRow)
    (hnn : UnitDistancePacked.NonnegativeOn g29Adj (List.range 29) 0 (certRowsToTerms rows))
    (I : Nat) (hind : UnitDistancePacked.Independent g29Adj I) (hb : I < 2 ^ 29) :
    (dualN : Int) * (if I.testBit 0 then 1 else 0) ≤
      (dualD : Int) + rowsScore I rows := by
  have h0 : 0 ≤ UnitDistancePacked.score I (certRowsToTerms rows) :=
    UnitDistancePacked.nonnegative_unconstrained g29Adj 29 (certRowsToTerms rows) hnn I hind hb
  simp only [certRowsToTerms, UnitDistancePacked.score, List.map_cons, intListSum_cons] at h0
  have htail := score_certRows_flatMap I rows
  unfold UnitDistancePacked.score at htail
  rw [htail] at h0
  have hs0 : UnitDistancePacked.submask 0 I := submask_zero_eq I
  by_cases hb0 : I.testBit 0 = true
  · have hs1 : UnitDistancePacked.submask 1 I := (submask_one_iff I).2 hb0
    simp [hs0, hs1, hb0] at h0 ⊢
    omega
  · have hs1 : ¬ UnitDistancePacked.submask 1 I := fun h => hb0 ((submask_one_iff I).1 h)
    simp [hs0, hs1, hb0] at h0 ⊢
    omega

theorem clique_cover_alpha_lt_quarter
    (n k : Nat) (hkn : 4 * k < n)
    (alphaG : Nat) (hcover : alphaG ≤ k) :
    ∃ kBound : Nat, alphaG ≤ kBound ∧ 4 * kBound < n :=
  ⟨k, hcover, hkn⟩

def pullSumCenter : List Nat → Nat
  | [] => 0
  | I :: Is => (if I.testBit 0 then 1 else 0) + pullSumCenter Is

def pullSumRows (rows : List CertRow) : List Nat → Int
  | [] => 0
  | I :: Is => rowsScore I rows + pullSumRows rows Is

theorem pullSum_g29_bound
    (rows : List CertRow)
    (hnn : UnitDistancePacked.NonnegativeOn g29Adj (List.range 29) 0 (certRowsToTerms rows))
    (Is : List Nat)
    (hind : ∀ I ∈ Is, UnitDistancePacked.Independent g29Adj I ∧ I < 2 ^ 29) :
    ((dualN * pullSumCenter Is : Nat) : Int) ≤
      ((Is.length * dualD : Nat) : Int) + pullSumRows rows Is := by
  induction Is with
  | nil => simp [pullSumCenter, pullSumRows]
  | cons I Is ih =>
    have ⟨hI1, hI2⟩ := hind I List.mem_cons_self
    have hI := g29_dual_lp_from_packed rows hnn I hI1 hI2
    have hrest := ih (fun x hx => hind x (List.mem_cons_of_mem _ hx))
    simp only [pullSumCenter, pullSumRows, List.length_cons]
    cases hb0 : I.testBit 0 <;> simp [hb0, Nat.mul_add, Nat.add_mul] at hI ⊢ <;> omega

theorem finite_blowup_alpha_lt_quarter
    (rows : List CertRow)
    (hnn : UnitDistancePacked.NonnegativeOn g29Adj (List.range 29) 0 (certRowsToTerms rows))
    (n cardS c delta : Nat)
    (hn : 0 < n)
    (Is : List Nat)
    (hind : ∀ I ∈ Is, UnitDistancePacked.Independent g29Adj I ∧ I < 2 ^ 29)
    (hcov : c * cardS ≤ pullSumCenter Is)
    (hfolner : pullSumRows rows Is ≤ (delta : Int))
    (hmargin : 4 * (Is.length * dualD + delta) < dualN * (c * n)) :
    4 * cardS < n ∧ cardS ≤ (n - 1) / 4 ∧ 4 * ((n - 1) / 4) < n := by
  have hsum := pullSum_g29_bound rows hnn Is hind
  have hmul : dualN * (c * cardS) ≤ dualN * pullSumCenter Is :=
    Nat.mul_le_mul_left dualN hcov
  have h4s : 4 * cardS < n := by
    by_cases hlt : 4 * cardS < n
    · exact hlt
    · have hle_n : n ≤ 4 * cardS := by omega
      have hcn : c * n ≤ c * (4 * cardS) := Nat.mul_le_mul_left c hle_n
      have hc4 : c * (4 * cardS) = 4 * (c * cardS) := by
        rw [← Nat.mul_assoc, Nat.mul_comm c 4, Nat.mul_assoc]
      rw [hc4] at hcn
      have hdcn : dualN * (c * n) ≤ dualN * (4 * (c * cardS)) :=
        Nat.mul_le_mul_left dualN hcn
      unfold dualN dualD at *
      omega
  refine ⟨h4s, ?_, ?_⟩
  · omega
  · omega

end Erdos1070UnitDistCore
