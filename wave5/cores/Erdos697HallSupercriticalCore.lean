/-
Copyright (c) 2026 Left to Solve Outside-Audit Pipeline. All rights reserved.
Zero-Mathlib (Init-only) formal core for Wave 5 Problem C:
  Erdos697.erdos_697.parts.ii (Hall 1992 supercritical threshold theorem, alpha > 1 / log 2).

Architecture:
  Section 1: Periodic sets of multiples and Davenport-Erdos finite-period division decomposition.
  Section 2: Explicit decoy falsification (single-prime Turan-Kubilius failure, repeated-prime
             square failure on squarefree CRT periods, endpoint and critical-ratio decoys).
  Section 3: Discrete sum algebra, Fubini double-sum swap, and constructive Paley-Zygmund
             Cauchy-Schwarz inequality in Nat.
  Section 4: Erdos-Renyi (1965) finite-group non-empty subset-product first moment, exact
             pairwise independence of distinct non-zero masks, second moment, and supercritical
             Paley-Zygmund concentration bounds (proving reduction hypothesis H1).
  Section 5: Exact divisibility counting on Z/LZ, union bound, Chebyshev prime-count
             concentration, and the master three-failure horizon density lower bound.
-/

namespace Erdos697HallSupercriticalCore

/-! ## Section 1: Periodic Sets of Multiples and Davenport-Erdos Period Decomposition -/

def isGoodDivisor (m B d : Nat) : Bool :=
  decide (1 < d) && decide (d < B) && (d % m == 1)

def anyBelow : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => false
  | k + 1, P => anyBelow k P || P k

def allBelowNat : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | k + 1, P => allBelowNat k P && P k

def hasGoodDivisor (m B n : Nat) : Bool :=
  anyBelow B (fun d => isGoodDivisor m B d && (n % d == 0))

def isPrimeTrial (p : Nat) : Bool :=
  decide (2 <= p) && allBelowNat p (fun f => !decide (2 <= f) || !(p % f == 0))

def hasPrimeGoodDivisor (m B n : Nat) : Bool :=
  anyBelow B (fun d => isPrimeTrial d && isGoodDivisor m B d && (n % d == 0))

def countRange (P : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => countRange P n + (if P n then 1 else 0)

theorem countRange_zero (P : Nat -> Bool) : countRange P 0 = 0 := rfl

theorem countRange_succ (P : Nat -> Bool) (n : Nat) :
    countRange P (n + 1) = countRange P n + (if P n then 1 else 0) := rfl

theorem countRange_le (P : Nat -> Bool) : ∀ n : Nat, countRange P n <= n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    rw [countRange_succ]
    have ih := countRange_le P n
    cases P n <;> simp <;> omega

theorem countRange_mono {P Q : Nat -> Bool} (hPQ : ∀ n : Nat, P n = true -> Q n = true) :
    ∀ N : Nat, countRange P N <= countRange Q N
  | 0 => Nat.le_refl 0
  | n + 1 => by
    rw [countRange_succ, countRange_succ]
    have ih := countRange_mono hPQ n
    cases hP : P n with
    | false =>
      cases Q n <;> simp <;> omega
    | true =>
      have hQ : Q n = true := hPQ n hP
      rw [hQ]
      simp
      omega

theorem countRange_congr {P Q : Nat -> Bool} (hPQ : ∀ n : Nat, P n = Q n) :
    ∀ N : Nat, countRange P N = countRange Q N
  | 0 => rfl
  | n + 1 => by
    rw [countRange_succ, countRange_succ, countRange_congr hPQ n, hPQ n]

theorem anyBelow_mono : ∀ (B : Nat) {P Q : Nat -> Bool},
    (∀ d : Nat, d < B -> P d = true -> Q d = true) ->
    anyBelow B P = true -> anyBelow B Q = true
  | 0, _, _, _, h => by contradiction
  | k + 1, P, Q, hPQ, h => by
    simp only [anyBelow] at h ⊢
    cases hPk : P k with
    | true =>
      have hQk : Q k = true := hPQ k (by omega) hPk
      rw [hQk]
      cases anyBelow k Q <;> rfl
    | false =>
      rw [hPk] at h
      have hprev : anyBelow k P = true := by
        cases h1 : anyBelow k P with
        | true => rfl
        | false => rw [h1] at h; contradiction
      have hQprev : anyBelow k Q = true :=
        anyBelow_mono k (fun d hd => hPQ d (by omega)) hprev
      rw [hQprev]
      rfl

theorem anyBelow_congr : ∀ (B : Nat) {P Q : Nat -> Bool},
    (∀ d : Nat, d < B -> P d = Q d) ->
    anyBelow B P = anyBelow B Q
  | 0, _, _, _ => rfl
  | k + 1, P, Q, hPQ => by
    simp only [anyBelow]
    rw [anyBelow_congr k (fun d hd => hPQ d (by omega)), hPQ k (by omega)]

theorem primeGood_implies_good (m B n : Nat) :
    hasPrimeGoodDivisor m B n = true -> hasGoodDivisor m B n = true := by
  unfold hasPrimeGoodDivisor hasGoodDivisor
  apply anyBelow_mono B
  intro d _ hd
  cases h1 : isPrimeTrial d <;> cases h2 : isGoodDivisor m B d <;> cases h3 : (n % d == 0) <;>
    simp [h1, h2, h3] at hd ⊢

theorem countRange_primeGood_le_good (m B N : Nat) :
    countRange (hasPrimeGoodDivisor m B) N <= countRange (hasGoodDivisor m B) N :=
  countRange_mono (primeGood_implies_good m B) N

theorem mod_add_period_eq_zero (n L d : Nat) (hdL : L % d = 0) :
    ((n + L) % d == 0) = (n % d == 0) := by
  have hmod : (n + L) % d = n % d := by
    rw [Nat.add_mod, hdL, Nat.add_zero, Nat.mod_mod]
  rw [hmod]

theorem hasGoodDivisor_periodic_of_dvd (m B L : Nat)
    (hL : ∀ d : Nat, isGoodDivisor m B d = true -> L % d = 0) (n : Nat) :
    hasGoodDivisor m B (n + L) = hasGoodDivisor m B n := by
  unfold hasGoodDivisor
  apply anyBelow_congr B
  intro d _
  cases hg : isGoodDivisor m B d with
  | false => rfl
  | true =>
    rw [mod_add_period_eq_zero n L d (hL d hg)]

theorem countRange_add (P : Nat -> Bool) (a : Nat) :
    ∀ b : Nat, countRange P (a + b) = countRange P a + countRange (fun k => P (a + k)) b
  | 0 => by simp [countRange]
  | b + 1 => by
    rw [← Nat.add_assoc, countRange_succ, countRange_add P a b, countRange_succ]
    omega

theorem countRange_add_period {P : Nat -> Bool} {L : Nat}
    (hper : ∀ n : Nat, P (n + L) = P n) (n : Nat) :
    countRange P (n + L) = countRange P n + countRange P L := by
  rw [Nat.add_comm n L, countRange_add P L n]
  have hshift : countRange (fun k => P (L + k)) n = countRange P n := by
    apply countRange_congr
    intro k
    rw [Nat.add_comm L k, hper k]
  rw [hshift, Nat.add_comm]

theorem countRange_mul_period {P : Nat -> Bool} {L : Nat}
    (hper : ∀ n : Nat, P (n + L) = P n) :
    ∀ q : Nat, countRange P (q * L) = q * countRange P L
  | 0 => by simp [countRange]
  | q + 1 => by
    rw [Nat.succ_mul, countRange_add_period hper (q * L),
      countRange_mul_period hper q, Nat.succ_mul]

private theorem period_shift_mul {P : Nat -> Bool} {L : Nat}
    (hper : ∀ n : Nat, P (n + L) = P n) (k : Nat) :
    ∀ q : Nat, P (q * L + k) = P k
  | 0 => by simp
  | q + 1 => by
    have hstep : (q + 1) * L + k = (q * L + k) + L := by
      rw [Nat.succ_mul]
      omega
    rw [hstep, hper (q * L + k)]
    exact period_shift_mul hper k q

theorem countRange_div_mod {P : Nat -> Bool} {L : Nat}
    (hper : ∀ n : Nat, P (n + L) = P n) (N : Nat) :
    countRange P N = (N / L) * countRange P L + countRange P (N % L) := by
  have hdecomp : N = (N / L) * L + N % L := by
    rw [Nat.mul_comm (N / L) L]
    exact (Nat.div_add_mod N L).symm
  conv =>
    lhs
    rw [hdecomp]
  rw [countRange_add P ((N / L) * L) (N % L), countRange_mul_period hper (N / L)]
  have hshift : countRange (fun k => P ((N / L) * L + k)) (N % L) = countRange P (N % L) :=
    countRange_congr (fun k => period_shift_mul hper k (N / L)) (N % L)
  rw [hshift]

theorem periodic_partial_lower {P : Nat -> Bool} {L : Nat} (hL : 0 < L)
    (hper : ∀ n : Nat, P (n + L) = P n) (N : Nat) :
    N * countRange P L <= L * countRange P N + L * countRange P L := by
  have hdiv : L * (N / L) + N % L = N := Nat.div_add_mod N L
  have hrem : N % L < L := Nat.mod_lt N hL
  have hNle : N <= L * (N / L) + L := by omega
  have hmul : N * countRange P L <= (L * (N / L) + L) * countRange P L :=
    Nat.mul_le_mul_right (countRange P L) hNle
  have hdm := countRange_div_mod hper N
  have hrhs : (L * (N / L) + L) * countRange P L =
      L * ((N / L) * countRange P L) + L * countRange P L := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hle2 : L * ((N / L) * countRange P L) <= L * countRange P N := by
    apply Nat.mul_le_mul_left L
    rw [hdm]
    omega
  omega

theorem periodic_partial_upper {P : Nat -> Bool} {L : Nat} (hL : 0 < L)
    (hper : ∀ n : Nat, P (n + L) = P n) (N : Nat) :
    L * countRange P N <= N * countRange P L + L * L := by
  have hdiv : L * (N / L) + N % L = N := Nat.div_add_mod N L
  have hrem : N % L < L := Nat.mod_lt N hL
  have hrem_cnt : countRange P (N % L) <= L :=
    Nat.le_trans (countRange_le P (N % L)) (Nat.le_of_lt hrem)
  have hdm := countRange_div_mod hper N
  have h1 : L * countRange P N = L * ((N / L) * countRange P L) + L * countRange P (N % L) := by
    rw [hdm, Nat.mul_add]
  have h2 : L * ((N / L) * countRange P L) = (L * (N / L)) * countRange P L :=
    (Nat.mul_assoc L (N / L) (countRange P L)).symm
  have h3 : (L * (N / L)) * countRange P L <= N * countRange P L :=
    Nat.mul_le_mul_right (countRange P L) (by omega)
  have h4 : L * countRange P (N % L) <= L * L :=
    Nat.mul_le_mul_left L hrem_cnt
  omega

/-! ## Section 2: Explicit Decoy Falsification Theorems -/

/-- Decoy NC1a: At m = 3, B = 7, there are zero primes p = 1 (mod 3) in (1, 7),
    so prime-only multiples count over period 12 is 0. -/
theorem decoy_m3_B7_prime_zero :
    countRange (hasPrimeGoodDivisor 3 7) 12 = 0 := rfl

/-- In contrast, composite divisor d = 4 = 2 * 2 = 1 (mod 3) lies in (1, 7)
    and hits 3 of the 12 residues in [0, 12) (density 1/4 > 0). -/
theorem decoy_m3_B7_full_pos :
    countRange (hasGoodDivisor 3 7) 12 = 3 := rfl

theorem decoy_m3_B7_strict_gap :
    countRange (hasPrimeGoodDivisor 3 7) 12 < countRange (hasGoodDivisor 3 7) 12 := by
  rw [decoy_m3_B7_prime_zero, decoy_m3_B7_full_pos]
  omega

private theorem split_140 (P : Nat -> Bool) :
    countRange P 140 =
      countRange P 35 + countRange (fun k => P (35 + k)) 35 +
      countRange (fun k => P (70 + k)) 35 + countRange (fun k => P (105 + k)) 35 := by
  have h1 : countRange P 140 = countRange P 105 + countRange (fun k => P (105 + k)) 35 :=
    countRange_add P 105 35
  have h2 : countRange P 105 = countRange P 70 + countRange (fun k => P (70 + k)) 35 :=
    countRange_add P 70 35
  have h3 : countRange P 70 = countRange P 35 + countRange (fun k => P (35 + k)) 35 :=
    countRange_add P 35 35
  omega

/-- Decoy NC1b: At m = 3, B = 11, over exact period L = 140 = lcm(4, 7, 10),
    prime-only divisors {7} hit 20/140 = 1/7, while composite divisors {4, 7, 10}
    hit 56/140 = 2/5. -/
theorem decoy_m3_B11_prime_count :
    countRange (hasPrimeGoodDivisor 3 11) 140 = 20 := by
  rw [split_140]
  have c0 : countRange (hasPrimeGoodDivisor 3 11) 35 = 5 := rfl
  have c1 : countRange (fun k => hasPrimeGoodDivisor 3 11 (35 + k)) 35 = 5 := rfl
  have c2 : countRange (fun k => hasPrimeGoodDivisor 3 11 (70 + k)) 35 = 5 := rfl
  have c3 : countRange (fun k => hasPrimeGoodDivisor 3 11 (105 + k)) 35 = 5 := rfl
  omega

theorem decoy_m3_B11_full_count :
    countRange (hasGoodDivisor 3 11) 140 = 56 := by
  rw [split_140]
  have c0 : countRange (hasGoodDivisor 3 11) 35 = 14 := rfl
  have c1 : countRange (fun k => hasGoodDivisor 3 11 (35 + k)) 35 = 14 := rfl
  have c2 : countRange (fun k => hasGoodDivisor 3 11 (70 + k)) 35 = 14 := rfl
  have c3 : countRange (fun k => hasGoodDivisor 3 11 (105 + k)) 35 = 14 := rfl
  omega

theorem decoy_m3_B11_exact_ratio :
    5 * countRange (hasGoodDivisor 3 11) 140 =
      14 * countRange (hasPrimeGoodDivisor 3 11) 140 := by
  rw [decoy_m3_B11_full_count, decoy_m3_B11_prime_count]

/-- Decoy NC8: On squarefree period L = 10 = 2 * 5, residue r = 2 is divisible by p = 2
    and p * p = 4 = 1 (mod 3), yet hasGoodDivisor 3 7 2 = false because 4 does not divide 2. -/
theorem decoy_repeated_prime_square_fails :
    (2 % 2 == 0) = true ∧ (4 % 3 == 1) = true ∧ hasGoodDivisor 3 7 2 = false :=
  ⟨rfl, rfl, rfl⟩

/-- Decoy NC7: Replacing strict left endpoint 1 < d by 1 <= d makes d = 1 an admissible
    divisor for every m >= 2, forcing density 1 even when actual good-divisor count is 0. -/
def hasInclusiveLeftDivisor (m B n : Nat) : Bool :=
  anyBelow B (fun d => decide (1 <= d) && decide (d < B) && (d % m == 1) && (n % d == 0))

theorem decoy_inclusive_left_endpoint_trivializes :
    countRange (hasGoodDivisor 5 5) 10 = 0 ∧
      countRange (hasInclusiveLeftDivisor 5 5) 10 = 10 :=
  ⟨rfl, rfl⟩

/-- Decoy NC4: At the critical boundary 2^k = N (for N >= 2), the Paley-Zygmund
    hitting ratio (2^k - 1) / (N + 2^k - 2) equals exactly 1 / 2, never approaching 1. -/
theorem decoy_critical_ratio_half (N k : Nat) (hN : 2 <= N) (hcrit : 2 ^ k = N) :
    2 * (2 ^ k - 1) = N + 2 ^ k - 2 := by
  omega

/-! ## Section 3: Discrete Sum Algebra, Fubini Double-Sum Swap, and Constructive Paley-Zygmund -/

def sumMap {α : Type} (f : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

def countPos {α : Type} (f : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: xs => (if 0 < f x then 1 else 0) + countPos f xs

def countZero {α : Type} (f : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: xs => (if f x == 0 then 1 else 0) + countZero f xs

theorem sumMap_nil {α : Type} (f : α -> Nat) : sumMap f [] = 0 := rfl

theorem sumMap_cons {α : Type} (f : α -> Nat) (x : α) (xs : List α) :
    sumMap f (x :: xs) = f x + sumMap f xs := rfl

theorem sumMap_append {α : Type} (f : α -> Nat) :
    ∀ xs ys : List α, sumMap f (xs ++ ys) = sumMap f xs + sumMap f ys
  | [], ys => by simp [sumMap]
  | x :: xs, ys => by
    simp [sumMap, sumMap_append f xs ys]
    omega

theorem sumMap_map {α β : Type} (f : β -> Nat) (g : α -> β) :
    ∀ xs : List α, sumMap f (xs.map g) = sumMap (fun x => f (g x)) xs
  | [] => rfl
  | x :: xs => by
    simp [sumMap, sumMap_map f g xs]

theorem sumMap_congr {α : Type} {f g : α -> Nat} {xs : List α}
    (hfg : ∀ x : α, x ∈ xs -> f x = g x) :
    sumMap f xs = sumMap g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumMap_cons, sumMap_cons, hfg x (List.mem_cons_self ..),
      ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]

theorem sumMap_const {α : Type} (c : Nat) :
    ∀ xs : List α, sumMap (fun _ => c) xs = xs.length * c
  | [] => by simp [sumMap]
  | x :: xs => by
    simp [sumMap, sumMap_const c xs, Nat.succ_mul]
    omega

theorem sumMap_add {α : Type} (f g : α -> Nat) :
    ∀ xs : List α, sumMap (fun x => f x + g x) xs = sumMap f xs + sumMap g xs
  | [] => rfl
  | x :: xs => by
    simp [sumMap, sumMap_add f g xs]
    omega

theorem sumMap_mul_left {α : Type} (c : Nat) (f : α -> Nat) :
    ∀ xs : List α, sumMap (fun x => c * f x) xs = c * sumMap f xs
  | [] => by simp [sumMap]
  | x :: xs => by
    simp [sumMap, sumMap_mul_left c f xs, Nat.mul_add]

theorem sumMap_le_sumMap {α : Type} {f g : α -> Nat} {xs : List α}
    (hfg : ∀ x : α, x ∈ xs -> f x <= g x) :
    sumMap f xs <= sumMap g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [sumMap_cons, sumMap_cons]
    have hx := hfg x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))
    omega

theorem sumMap_flatMap {α β : Type} (f : β -> Nat) (g : α -> List β) :
    ∀ xs : List α, sumMap f (xs.flatMap g) = sumMap (fun x => sumMap f (g x)) xs
  | [] => rfl
  | x :: xs => by
    simp [List.flatMap_cons, sumMap_append, sumMap_cons, sumMap_flatMap f g xs]

/-- Exact discrete Fubini theorem: swapping finite double summation order. -/
theorem sumMap_swap {α β : Type} (h : α -> β -> Nat) (xs : List α) (ys : List β) :
    sumMap (fun x => sumMap (fun y => h x y) ys) xs =
      sumMap (fun y => sumMap (fun x => h x y) xs) ys := by
  induction xs with
  | nil =>
    symm
    have hzero : sumMap (fun _ => 0) ys = 0 := by
      rw [sumMap_const 0, Nat.mul_zero]
    exact hzero
  | cons x xs ih =>
    rw [sumMap_cons, ih]
    symm
    exact sumMap_add (fun y => h x y) (fun y => sumMap (fun x1 => h x1 y) xs) ys

theorem countPos_add_countZero {α : Type} (f : α -> Nat) :
    ∀ xs : List α, countPos f xs + countZero f xs = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := countPos_add_countZero f xs
    unfold countPos countZero
    cases hfx : f x with
    | zero =>
      simp
      omega
    | succ m =>
      simp
      omega

theorem sumMap_eq_zero_of_countPos_eq_zero {α : Type} (f : α -> Nat) :
    ∀ xs : List α, countPos f xs = 0 -> sumMap f xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    unfold countPos at h
    cases hfx : f x with
    | zero =>
      rw [hfx] at h
      simp at h
      rw [sumMap_cons, hfx, Nat.zero_add]
      exact sumMap_eq_zero_of_countPos_eq_zero f xs h
    | succ m =>
      rw [hfx] at h
      simp at h

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b <= a * a + b * b := by
  by_cases hab : a <= b
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have h1 : 2 * a * (a + d) = 2 * (a * a) + 2 * (a * d) := by
      calc
        2 * a * (a + d) = 2 * (a * (a + d)) := Nat.mul_assoc 2 a (a + d)
        _ = 2 * (a * a + a * d) := by rw [Nat.mul_add]
        _ = 2 * (a * a) + 2 * (a * d) := Nat.mul_add 2 (a * a) (a * d)
    have h2 : a * a + (a + d) * (a + d) = 2 * (a * a) + 2 * (a * d) + d * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d a]
      omega
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have h1 : 2 * (b + d) * b = 2 * (b * b) + 2 * (b * d) := by
      calc
        2 * (b + d) * b = 2 * ((b + d) * b) := Nat.mul_assoc 2 (b + d) b
        _ = 2 * (b * b + d * b) := by rw [Nat.add_mul]
        _ = 2 * (b * b + b * d) := by rw [Nat.mul_comm d b]
        _ = 2 * (b * b) + 2 * (b * d) := Nat.mul_add 2 (b * b) (b * d)
    have h2 : (b + d) * (b + d) + b * b = 2 * (b * b) + 2 * (b * d) + d * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d b]
      omega
    omega

/-- Constructive discrete Paley-Zygmund / Cauchy-Schwarz inequality in Nat:
    (sum_{x in xs} f(x))^2 <= #{x in xs : f(x) > 0} * sum_{x in xs} f(x)^2. -/
theorem paley_zygmund_nat {α : Type} (f : α -> Nat) :
    ∀ xs : List α,
      (sumMap f xs) * (sumMap f xs) <=
        (countPos f xs) * (sumMap (fun x => f x * f x) xs)
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := paley_zygmund_nat f xs
    let v := f x
    let A := sumMap f xs
    let C := countPos f xs
    let S := sumMap (fun y => f y * f y) xs
    have hv_def : f x = v := rfl
    have hA_def : sumMap f xs = A := rfl
    have hC_def : countPos f xs = C := rfl
    have hS_def : sumMap (fun y => f y * f y) xs = S := rfl
    by_cases hv : 0 < v
    · have hhead : countPos f (x :: xs) = 1 + C := by
        unfold countPos
        rw [hv_def, hC_def]
        simp [hv]
      rw [sumMap_cons, sumMap_cons, hhead, hv_def, hA_def, hS_def]
      by_cases hC : C = 0
      · have hA0 : A = 0 := by
          rw [← hA_def]
          exact sumMap_eq_zero_of_countPos_eq_zero f xs (by rw [hC_def]; exact hC)
        rw [hC, hA0]
        simp [Nat.mul_add]
      · have hCpos : 0 < C := Nat.pos_of_ne_zero hC
        have hihCS : A * A <= C * S := ih
        have hcross_scaled : C * (2 * v * A) <= C * (C * (v * v) + S) := by
          have hsq := two_mul_le_sq_add_sq (C * v) A
          have hrew1 : 2 * (C * v) * A = C * (2 * v * A) := by
            calc
              2 * (C * v) * A = (2 * C) * v * A := by rw [Nat.mul_assoc 2 C v]
              _ = (C * 2) * v * A := by rw [Nat.mul_comm 2 C]
              _ = C * (2 * v * A) := by simp [Nat.mul_assoc]
          have hrew2 : (C * v) * (C * v) = C * (C * (v * v)) := by
            calc
              (C * v) * (C * v) = C * (v * (C * v)) := by rw [Nat.mul_assoc]
              _ = C * ((v * C) * v) := by rw [Nat.mul_assoc v C v]
              _ = C * ((C * v) * v) := by rw [Nat.mul_comm v C]
              _ = C * (C * (v * v)) := by rw [Nat.mul_assoc C v v]
          calc
            C * (2 * v * A) = 2 * (C * v) * A := hrew1.symm
            _ <= (C * v) * (C * v) + A * A := hsq
            _ <= C * (C * (v * v)) + C * S := by
              rw [hrew2]
              exact Nat.add_le_add_left hihCS _
            _ = C * (C * (v * v) + S) := (Nat.mul_add C (C * (v * v)) S).symm
        have hcross : 2 * v * A <= C * (v * v) + S :=
          Nat.le_of_mul_le_mul_left hcross_scaled hCpos
        have hexpL : (v + A) * (v + A) = v * v + 2 * v * A + A * A := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm A v]
          have h2 : v * A + v * A = 2 * v * A := by
            rw [Nat.two_mul, Nat.add_mul]
          omega
        have hexpR : (1 + C) * (v * v + S) = v * v + (C * (v * v) + S) + C * S := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
          omega
        omega
    · have hv0 : v = 0 := by omega
      have hhead : countPos f (x :: xs) = C := by
        unfold countPos
        rw [hv_def, hC_def]
        simp [hv]
      rw [sumMap_cons, sumMap_cons, hhead, hv_def, hA_def, hS_def, hv0]
      simpa using ih

/-! ## Section 4: Erdos-Renyi (1965) Finite-Group Subset-Product Moments and Supercritical Bound -/

structure FinGroup (N : Nat) where
  op : Nat -> Nat -> Nat
  e0 : Nat
  inv : Nat -> Nat
  e0_lt : e0 < N
  op_lt : ∀ x y : Nat, x < N -> y < N -> op x y < N
  inv_lt : ∀ x : Nat, x < N -> inv x < N
  op_assoc : ∀ x y z : Nat, x < N -> y < N -> z < N -> op (op x y) z = op x (op y z)
  op_e0_left : ∀ x : Nat, x < N -> op e0 x = x
  op_e0_right : ∀ x : Nat, x < N -> op x e0 = x
  op_inv_left : ∀ x : Nat, x < N -> op (inv x) x = e0
  op_inv_right : ∀ x : Nat, x < N -> op x (inv x) = e0

/-- Cyclic group Z/NZ of order N > 0 (models (Z/pZ)^x of order p - 1 for prime p). -/
def cyclicAddGroup (N : Nat) (hN : 0 < N) : FinGroup N where
  op := fun x y => (x + y) % N
  e0 := 0
  inv := fun x => (N - x % N) % N
  e0_lt := hN
  op_lt := fun _ _ _ _ => Nat.mod_lt _ hN
  inv_lt := fun _ _ => Nat.mod_lt _ hN
  op_assoc := fun x y z _ _ _ => by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  op_e0_left := fun x hx => by
    rw [Nat.zero_add, Nat.mod_eq_of_lt hx]
  op_e0_right := fun x hx => by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  op_inv_left := fun x hx => by
    rw [Nat.mod_eq_of_lt hx]
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hlt : N - x < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : N - x + x = N := by omega
      rw [hsum, Nat.mod_self]
  op_inv_right := fun x hx => by
    rw [Nat.mod_eq_of_lt hx]
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hlt : N - x < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : x + (N - x) = N := by omega
      rw [hsum, Nat.mod_self]

/-- Non-cyclic 2-torsion Klein 4-group C2 x C2 (isomorphic to (Z/8Z)^x and (Z/12Z)^x). -/
def kleinOp (x y : Nat) : Nat :=
  (x / 2 + y / 2) % 2 * 2 + (x % 2 + y % 2) % 2

def kleinFourGroup : FinGroup 4 where
  op := kleinOp
  e0 := 0
  inv := fun x => x % 4
  e0_lt := by omega
  op_lt := fun x y _ _ => by unfold kleinOp; omega
  inv_lt := fun x _ => by omega
  op_assoc := fun x y z _ _ _ => by unfold kleinOp; omega
  op_e0_left := fun x hx => by unfold kleinOp; omega
  op_e0_right := fun x hx => by unfold kleinOp; omega
  op_inv_left := fun x hx => by unfold kleinOp; omega
  op_inv_right := fun x hx => by unfold kleinOp; omega

theorem FinGroup.op_right_solve {N : Nat} (G : FinGroup N) {x c b : Nat}
    (hx : x < N) (hc : c < N) (hb : b < N) :
    G.op x c = b ↔ x = G.op b (G.inv c) := by
  constructor
  · intro h
    have h1 : G.op (G.op x c) (G.inv c) = G.op b (G.inv c) := by rw [h]
    rw [G.op_assoc x c (G.inv c) hx hc (G.inv_lt c hc),
      G.op_inv_right c hc, G.op_e0_right x hx] at h1
    exact h1
  · intro h
    rw [h, G.op_assoc b (G.inv c) c hb (G.inv_lt c hc) hc,
      G.op_inv_left c hc, G.op_e0_right b hb]

def indBool (b : Bool) : Nat := if b then 1 else 0

theorem sumMap_range_succ (f : Nat -> Nat) (n : Nat) :
    sumMap f (List.range (n + 1)) = sumMap f (List.range n) + f n := by
  rw [List.range_succ, sumMap_append]
  simp [sumMap]

theorem sumMap_range_eq_single (u : Nat) :
    ∀ n : Nat, sumMap (fun x => indBool (x == u)) (List.range n) = (if u < n then 1 else 0)
  | 0 => by simp [sumMap]
  | n + 1 => by
    rw [sumMap_range_succ, sumMap_range_eq_single u n]
    by_cases hlt : u < n
    · have hne : (n == u) = false := beq_false_of_ne (by omega)
      have hlt2 : u < n + 1 := by omega
      simp [indBool, hlt, hlt2, hne]
    · by_cases heq : u = n
      · subst heq
        simp [indBool]
      · have hne : (n == u) = false := beq_false_of_ne (by omega)
        have hnlt : ¬ (u < n + 1) := by omega
        simp [indBool, hlt, hnlt, hne]

theorem FinGroup.sum_op_right_eq_one {N : Nat} (G : FinGroup N) {c b : Nat}
    (hc : c < N) (hb : b < N) :
    sumMap (fun x => indBool (G.op x c == b)) (List.range N) = 1 := by
  let u := G.op b (G.inv c)
  have hu : u < N := G.op_lt b (G.inv c) hb (G.inv_lt c hc)
  have hcongr :
      sumMap (fun x => indBool (G.op x c == b)) (List.range N) =
        sumMap (fun x => indBool (x == u)) (List.range N) := by
    apply sumMap_congr
    intro x hx
    have hxlt : x < N := List.mem_range.mp hx
    have hiff : G.op x c = b ↔ x = u := G.op_right_solve hxlt hc hb
    by_cases hxu : x = u
    · have hop : G.op x c = b := hiff.mpr hxu
      have hb1 : (G.op x c == b) = true := beq_iff_eq.mpr hop
      have hb2 : (x == u) = true := beq_iff_eq.mpr hxu
      rw [hb1, hb2]
    · have hnop : G.op x c ≠ b := fun h => hxu (hiff.mp h)
      have hb1 : (G.op x c == b) = false := beq_false_of_ne hnop
      have hb2 : (x == u) = false := beq_false_of_ne hxu
      rw [hb1, hb2]
  rw [hcongr, sumMap_range_eq_single u N]
  simp [hu]

def tuples (N : Nat) : Nat -> List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range N).flatMap (fun x => (tuples N k).map (fun xs => x :: xs))

def masks : Nat -> List (List Bool)
  | 0 => [[]]
  | k + 1 => (masks k).map (fun es => false :: es) ++ (masks k).map (fun es => true :: es)

def isNonZeroMask : List Bool -> Bool
  | [] => false
  | b :: bs => b || isNonZeroMask bs

def nzMasks (k : Nat) : List (List Bool) :=
  (masks k).filter isNonZeroMask

def subProd {N : Nat} (G : FinGroup N) : List Bool -> List Nat -> Nat
  | [], _ => G.e0
  | _, [] => G.e0
  | false :: es, _ :: xs => subProd G es xs
  | true :: es, x :: xs => G.op x (subProd G es xs)

private theorem flatMap_cons_length (N : Nat) (ts : List (List Nat)) :
    ∀ rs : List Nat,
      (rs.flatMap (fun x => ts.map (fun xs => x :: xs))).length = rs.length * ts.length
  | [] => by simp
  | r :: rs => by
    simp [List.flatMap_cons, flatMap_cons_length N ts rs, Nat.succ_mul]
    omega

theorem tuples_length (N : Nat) : ∀ k : Nat, (tuples N k).length = N ^ k
  | 0 => rfl
  | k + 1 => by
    unfold tuples
    rw [flatMap_cons_length N (tuples N k) (List.range N), List.length_range,
      tuples_length N k, Nat.pow_succ, Nat.mul_comm]

theorem tuples_all_lt {N : Nat} :
    ∀ {k : Nat} {a : List Nat}, a ∈ tuples N k -> a.length = k ∧ (∀ x : Nat, x ∈ a -> x < N)
  | 0, a, ha => by
    simp [tuples] at ha
    subst ha
    exact ⟨rfl, fun _ h => nomatch h⟩
  | k + 1, a, ha => by
    simp [tuples, List.mem_flatMap] at ha
    obtain ⟨x, hxlt, xs, hxs, rfl⟩ := ha
    obtain ⟨hlen, hall⟩ := tuples_all_lt hxs
    refine ⟨by simp [hlen], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hxlt
    · exact hall y hmem

theorem subProd_lt {N : Nat} (G : FinGroup N) :
    ∀ (e : List Bool) (a : List Nat),
      (∀ x : Nat, x ∈ a -> x < N) -> subProd G e a < N
  | [], _, _ => G.e0_lt
  | _ :: _, [], _ => G.e0_lt
  | false :: es, _ :: xs, hall =>
    subProd_lt G es xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
  | true :: es, x :: xs, hall =>
    G.op_lt x (subProd G es xs)
      (hall x (List.mem_cons_self ..))
      (subProd_lt G es xs (fun y hy => hall y (List.mem_cons_of_mem _ hy)))

theorem subProd_eq_e0_of_zeroMask {N : Nat} (G : FinGroup N) :
    ∀ (e : List Bool) (a : List Nat), isNonZeroMask e = false -> subProd G e a = G.e0
  | [], _, _ => rfl
  | b :: _, [], _ => by cases b <;> rfl
  | false :: bs, _ :: xs, h => by
    simp [isNonZeroMask] at h
    exact subProd_eq_e0_of_zeroMask G bs xs h
  | true :: _, _ :: _, h => by
    simp [isNonZeroMask] at h

theorem isNonZeroMask_pos_len : ∀ {e : List Bool}, isNonZeroMask e = true -> 1 <= e.length
  | [], h => by contradiction
  | _ :: _, _ => by simp

private theorem all_zero_masks_eq :
    ∀ {m : Nat} {u v : List Bool},
      u.length = m -> v.length = m ->
      isNonZeroMask u = false -> isNonZeroMask v = false -> u = v
  | 0, [], [], _, _, _, _ => rfl
  | 0, _ :: _, _, hu, _, _, _ => by simp at hu
  | 0, [], _ :: _, _, hv, _, _ => by simp at hv
  | m + 1, false :: us, false :: vs, hu, hv, huz, hvz => by
    simp [isNonZeroMask] at hu hv huz hvz
    rw [all_zero_masks_eq hu hv huz hvz]
  | m + 1, true :: _, _, _, _, huz, _ => by simp [isNonZeroMask] at huz
  | m + 1, _, true :: _, _, _, _, hvz => by simp [isNonZeroMask] at hvz
  | m + 1, [], _, hu, _, _, _ => by simp at hu
  | m + 1, _, [], _, hv, _, _ => by simp at hv

/-- Erdos-Renyi Single-Mask Uniformity Lemma:
    Every non-zero mask e of length k hits every target b < N on exactly N^(k - 1) tuples. -/
theorem erdos_renyi_single_mask_count {N : Nat} (G : FinGroup N) :
    ∀ (k : Nat) (e : List Bool) (b : Nat),
      e.length = k -> isNonZeroMask e = true -> b < N ->
      sumMap (fun a => indBool (subProd G e a == b)) (tuples N k) = N ^ (k - 1)
  | 0, e, _, hlen, hnz, _ => by
    cases e with
    | nil => contradiction
    | cons _ _ => simp at hlen
  | k + 1, [], _, hlen, _, _ => by simp at hlen
  | k + 1, false :: es, b, hlen, hnz, hb => by
    have hes_len : es.length = k := by simp at hlen; exact hlen
    have hes_nz : isNonZeroMask es = true := by simpa [isNonZeroMask] using hnz
    have hk_pos : 1 <= k := by
      rw [← hes_len]
      exact isNonZeroMask_pos_len hes_nz
    unfold tuples
    rw [sumMap_flatMap]
    have hinner :
        ∀ x : Nat,
          sumMap (fun a => indBool (subProd G (false :: es) a == b))
            ((tuples N k).map (fun xs => x :: xs)) = N ^ (k - 1) := by
      intro x
      rw [sumMap_map]
      exact erdos_renyi_single_mask_count G k es b hes_len hes_nz hb
    have hconst :
        sumMap (fun x => sumMap (fun a => indBool (subProd G (false :: es) a == b))
          ((tuples N k).map (fun xs => x :: xs))) (List.range N) =
        sumMap (fun _ => N ^ (k - 1)) (List.range N) :=
      sumMap_congr (fun x _ => hinner x)
    rw [hconst, sumMap_const, List.length_range]
    have hpow : N * (N ^ (k - 1)) = N ^ k := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc
        N * (N ^ (k - 1)) = (N ^ (k - 1)) * N := Nat.mul_comm _ _
        _ = N ^ ((k - 1) + 1) := (Nat.pow_succ N (k - 1)).symm
        _ = N ^ k := by rw [hk1]
    simpa using hpow
  | k + 1, true :: es, b, _, _, hb => by
    unfold tuples
    rw [sumMap_flatMap]
    have hrew :
        sumMap (fun x => sumMap (fun a => indBool (subProd G (true :: es) a == b))
          ((tuples N k).map (fun xs => x :: xs))) (List.range N) =
        sumMap (fun x => sumMap (fun xs => indBool (G.op x (subProd G es xs) == b))
          (tuples N k)) (List.range N) := by
      apply sumMap_congr
      intro x _
      rw [sumMap_map]
      rfl
    rw [hrew, sumMap_swap]
    have hinner :
        ∀ xs : List Nat, xs ∈ tuples N k ->
          sumMap (fun x => indBool (G.op x (subProd G es xs) == b)) (List.range N) = 1 := by
      intro xs hxs
      obtain ⟨_, hall⟩ := tuples_all_lt hxs
      exact G.sum_op_right_eq_one (subProd_lt G es xs hall) hb
    rw [sumMap_congr hinner, sumMap_const, tuples_length, Nat.mul_one]
    simp

theorem distinct_nonzero_masks_len_ge_two :
    ∀ {k : Nat} {e1 e2 : List Bool},
      e1.length = k -> e2.length = k ->
      isNonZeroMask e1 = true -> isNonZeroMask e2 = true -> e1 ≠ e2 -> 2 <= k
  | 0, e1, _, h1, _, hnz1, _, _ => by
    cases e1 with
    | nil => contradiction
    | cons _ _ => simp at h1
  | 1, [b1], [b2], _, _, hnz1, hnz2, hne => by
    cases b1 <;> cases b2 <;> simp [isNonZeroMask] at hnz1 hnz2 hne
  | 1, [], _, h1, _, _, _, _ => by simp at h1
  | 1, _ :: _ :: _, _, h1, _, _, _, _ => by simp at h1
  | 1, [_], [], _, h2, _, _, _ => by simp at h2
  | 1, [_], _ :: _ :: _, _, h2, _, _, _ => by simp at h2
  | k + 2, _, _, _, _, _, _, _ => by omega

/-- Erdos-Renyi Exact Pairwise Independence Theorem:
    For ANY finite group G of order N (abelian or non-abelian), ANY two distinct non-zero masks
    e1 != e2 of length k, and ANY targets b1 < N, b2 < N, the joint event
    (subProd G e1 a == b1 && subProd G e2 a == b2) holds on exactly N^(k - 2) tuples. -/
theorem erdos_renyi_pairwise_independence {N : Nat} (G : FinGroup N) :
    ∀ (k : Nat) (e1 e2 : List Bool) (b1 b2 : Nat),
      e1.length = k -> e2.length = k ->
      isNonZeroMask e1 = true -> isNonZeroMask e2 = true -> e1 ≠ e2 ->
      b1 < N -> b2 < N ->
      sumMap (fun a => indBool ((subProd G e1 a == b1) && (subProd G e2 a == b2)))
        (tuples N k) = N ^ (k - 2)
  | 0, e1, e2, _, _, h1, h2, hnz1, hnz2, hne, _, _ => by
    have hk2 := distinct_nonzero_masks_len_ge_two h1 h2 hnz1 hnz2 hne
    omega
  | k + 1, [], _, _, _, h1, _, _, _, _, _, _ => by simp at h1
  | k + 1, _ :: _, [], _, _, _, h2, _, _, _, _, _ => by simp at h2
  | k + 1, h1 :: t1, h2 :: t2, b1, b2, hl1, hl2, hnz1, hnz2, hne, hb1, hb2 => by
    have htl1 : t1.length = k := by simp at hl1; exact hl1
    have htl2 : t2.length = k := by simp at hl2; exact hl2
    unfold tuples
    rw [sumMap_flatMap]
    cases h1 with
    | false =>
      have ht1_nz : isNonZeroMask t1 = true := by simpa [isNonZeroMask] using hnz1
      cases h2 with
      | false =>
        have ht2_nz : isNonZeroMask t2 = true := by simpa [isNonZeroMask] using hnz2
        have ht_ne : t1 ≠ t2 := fun h => hne (by rw [h])
        have hk2 : 2 <= k := distinct_nonzero_masks_len_ge_two htl1 htl2 ht1_nz ht2_nz ht_ne
        have hinner :
            ∀ x : Nat,
              sumMap (fun a =>
                indBool ((subProd G (false :: t1) a == b1) && (subProd G (false :: t2) a == b2)))
                ((tuples N k).map (fun xs => x :: xs)) = N ^ (k - 2) := by
          intro x
          rw [sumMap_map]
          exact erdos_renyi_pairwise_independence G k t1 t2 b1 b2
            htl1 htl2 ht1_nz ht2_nz ht_ne hb1 hb2
        rw [sumMap_congr (fun x _ => hinner x), sumMap_const, List.length_range]
        have hpow : N * (N ^ (k - 2)) = N ^ ((k + 1) - 2) := by
          have hk_eq : (k - 2) + 1 = (k + 1) - 2 := by omega
          calc
            N * (N ^ (k - 2)) = (N ^ (k - 2)) * N := Nat.mul_comm _ _
            _ = N ^ ((k - 2) + 1) := (Nat.pow_succ N (k - 2)).symm
            _ = N ^ ((k + 1) - 2) := by rw [hk_eq]
        exact hpow
      | true =>
        have hrew :
            sumMap (fun x => sumMap (fun a =>
              indBool ((subProd G (false :: t1) a == b1) && (subProd G (true :: t2) a == b2)))
              ((tuples N k).map (fun xs => x :: xs))) (List.range N) =
            sumMap (fun x => sumMap (fun xs =>
              indBool ((subProd G t1 xs == b1) && (G.op x (subProd G t2 xs) == b2)))
              (tuples N k)) (List.range N) := by
          apply sumMap_congr
          intro x _
          rw [sumMap_map]
          rfl
        rw [hrew, sumMap_swap]
        have hinner :
            ∀ xs : List Nat, xs ∈ tuples N k ->
              sumMap (fun x =>
                indBool ((subProd G t1 xs == b1) && (G.op x (subProd G t2 xs) == b2)))
                (List.range N) =
              indBool (subProd G t1 xs == b1) := by
          intro xs hxs
          cases hc1 : (subProd G t1 xs == b1) with
          | false =>
            have hzero :
                sumMap (fun x => indBool (false && (G.op x (subProd G t2 xs) == b2)))
                  (List.range N) =
                sumMap (fun _ => 0) (List.range N) :=
              sumMap_congr (fun _ _ => rfl)
            rw [hzero, sumMap_const, Nat.mul_zero]
            rfl
          | true =>
            obtain ⟨_, hall⟩ := tuples_all_lt hxs
            have hone := G.sum_op_right_eq_one (subProd_lt G t2 xs hall) hb2
            simpa [indBool] using hone
        rw [sumMap_congr hinner]
        simpa using erdos_renyi_single_mask_count G k t1 b1 htl1 ht1_nz hb1
    | true =>
      cases h2 with
      | false =>
        have ht2_nz : isNonZeroMask t2 = true := by simpa [isNonZeroMask] using hnz2
        have hrew :
            sumMap (fun x => sumMap (fun a =>
              indBool ((subProd G (true :: t1) a == b1) && (subProd G (false :: t2) a == b2)))
              ((tuples N k).map (fun xs => x :: xs))) (List.range N) =
            sumMap (fun x => sumMap (fun xs =>
              indBool ((G.op x (subProd G t1 xs) == b1) && (subProd G t2 xs == b2)))
              (tuples N k)) (List.range N) := by
          apply sumMap_congr
          intro x _
          rw [sumMap_map]
          rfl
        rw [hrew, sumMap_swap]
        have hinner :
            ∀ xs : List Nat, xs ∈ tuples N k ->
              sumMap (fun x =>
                indBool ((G.op x (subProd G t1 xs) == b1) && (subProd G t2 xs == b2)))
                (List.range N) =
              indBool (subProd G t2 xs == b2) := by
          intro xs hxs
          cases hc2 : (subProd G t2 xs == b2) with
          | false =>
            have hzero :
                sumMap (fun x => indBool ((G.op x (subProd G t1 xs) == b1) && false))
                  (List.range N) =
                sumMap (fun _ => 0) (List.range N) :=
              sumMap_congr (fun _ _ => by simp [indBool])
            rw [hzero, sumMap_const, Nat.mul_zero]
            rfl
          | true =>
            obtain ⟨_, hall⟩ := tuples_all_lt hxs
            have hone := G.sum_op_right_eq_one (subProd_lt G t1 xs hall) hb1
            have hsimp :
                sumMap (fun x => indBool ((G.op x (subProd G t1 xs) == b1) && true))
                  (List.range N) =
                sumMap (fun x => indBool (G.op x (subProd G t1 xs) == b1))
                  (List.range N) :=
              sumMap_congr (fun _ _ => by simp)
            rw [hsimp, hone]
            rfl
        rw [sumMap_congr hinner]
        simpa using erdos_renyi_single_mask_count G k t2 b2 htl2 ht2_nz hb2
      | true =>
        have ht_ne : t1 ≠ t2 := fun h => hne (by rw [h])
        have hleft_solve :
            ∀ {x p b : Nat}, x < N -> p < N -> b < N ->
              (G.op x p == b) = (p == G.op (G.inv x) b) := by
          intro x p b hx hp hb
          by_cases hpb : p = G.op (G.inv x) b
          · have hop : G.op x p = b := by
              rw [hpb, ← G.op_assoc x (G.inv x) b hx (G.inv_lt x hx) hb,
                G.op_inv_right x hx, G.op_e0_left b hb]
            have hb_lhs : (G.op x p == b) = true := beq_iff_eq.mpr hop
            have hb_rhs : (p == G.op (G.inv x) b) = true := beq_iff_eq.mpr hpb
            rw [hb_lhs, hb_rhs]
          · have hnop : G.op x p ≠ b := by
              intro hop
              apply hpb
              have h1 : G.op (G.inv x) (G.op x p) = G.op (G.inv x) b := by rw [hop]
              rw [← G.op_assoc (G.inv x) x p (G.inv_lt x hx) hx hp,
                G.op_inv_left x hx, G.op_e0_left p hp] at h1
              exact h1
            rw [beq_false_of_ne hnop, beq_false_of_ne hpb]
        cases ht1 : isNonZeroMask t1 with
        | true =>
          cases ht2 : isNonZeroMask t2 with
          | true =>
            have hk2 : 2 <= k := distinct_nonzero_masks_len_ge_two htl1 htl2 ht1 ht2 ht_ne
            have hinner :
                ∀ x : Nat, x ∈ List.range N ->
                  sumMap (fun a =>
                    indBool ((subProd G (true :: t1) a == b1) && (subProd G (true :: t2) a == b2)))
                    ((tuples N k).map (fun xs => x :: xs)) = N ^ (k - 2) := by
              intro x hx
              have hxlt : x < N := List.mem_range.mp hx
              rw [sumMap_map]
              dsimp only [subProd]
              have hshift :
                  sumMap (fun xs =>
                    indBool ((G.op x (subProd G t1 xs) == b1) && (G.op x (subProd G t2 xs) == b2)))
                    (tuples N k) =
                  sumMap (fun xs =>
                    indBool ((subProd G t1 xs == G.op (G.inv x) b1) &&
                      (subProd G t2 xs == G.op (G.inv x) b2)))
                    (tuples N k) := by
                apply sumMap_congr
                intro xs hxs
                obtain ⟨_, hall⟩ := tuples_all_lt hxs
                rw [hleft_solve hxlt (subProd_lt G t1 xs hall) hb1,
                  hleft_solve hxlt (subProd_lt G t2 xs hall) hb2]
              rw [hshift]
              exact erdos_renyi_pairwise_independence G k t1 t2
                (G.op (G.inv x) b1) (G.op (G.inv x) b2)
                htl1 htl2 ht1 ht2 ht_ne
                (G.op_lt _ _ (G.inv_lt x hxlt) hb1)
                (G.op_lt _ _ (G.inv_lt x hxlt) hb2)
            rw [sumMap_congr hinner, sumMap_const, List.length_range]
            have hpow : N * (N ^ (k - 2)) = N ^ ((k + 1) - 2) := by
              have hk_eq : (k - 2) + 1 = (k + 1) - 2 := by omega
              calc
                N * (N ^ (k - 2)) = (N ^ (k - 2)) * N := Nat.mul_comm _ _
                _ = N ^ ((k - 2) + 1) := (Nat.pow_succ N (k - 2)).symm
                _ = N ^ ((k + 1) - 2) := by rw [hk_eq]
            exact hpow
          | false =>
            have hinner :
                ∀ x : Nat, x ∈ List.range N ->
                  sumMap (fun a =>
                    indBool ((subProd G (true :: t1) a == b1) && (subProd G (true :: t2) a == b2)))
                    ((tuples N k).map (fun xs => x :: xs)) =
                  (N ^ (k - 1)) * indBool (x == b2) := by
              intro x hx
              have hxlt : x < N := List.mem_range.mp hx
              rw [sumMap_map]
              dsimp only [subProd]
              by_cases hxb2 : x = b2
              · subst hxb2
                have hsimp :
                    sumMap (fun xs =>
                      indBool ((G.op x (subProd G t1 xs) == b1) &&
                        (G.op x (subProd G t2 xs) == x)))
                      (tuples N k) =
                    sumMap (fun xs =>
                      indBool (subProd G t1 xs == G.op (G.inv x) b1))
                      (tuples N k) := by
                  apply sumMap_congr
                  intro xs hxs
                  obtain ⟨_, hall⟩ := tuples_all_lt hxs
                  rw [subProd_eq_e0_of_zeroMask G t2 xs ht2, G.op_e0_right x hxlt,
                    hleft_solve hxlt (subProd_lt G t1 xs hall) hb1]
                  simp
                rw [hsimp,
                  erdos_renyi_single_mask_count G k t1 (G.op (G.inv x) b1)
                    htl1 ht1 (G.op_lt _ _ (G.inv_lt x hxlt) hb1)]
                simp [indBool]
              · have hzero :
                    sumMap (fun xs =>
                      indBool ((G.op x (subProd G t1 xs) == b1) &&
                        (G.op x (subProd G t2 xs) == b2)))
                      (tuples N k) =
                    sumMap (fun _ => 0) (tuples N k) := by
                  apply sumMap_congr
                  intro xs _
                  rw [subProd_eq_e0_of_zeroMask G t2 xs ht2, G.op_e0_right x hxlt,
                    beq_false_of_ne hxb2]
                  simp [indBool]
                rw [hzero, sumMap_const, Nat.mul_zero, beq_false_of_ne hxb2]
                simp [indBool]
            rw [sumMap_congr hinner, sumMap_mul_left, sumMap_range_eq_single b2 N]
            simp [hb2]
        | false =>
          have ht2 : isNonZeroMask t2 = true := by
            cases h2z : isNonZeroMask t2 with
            | true => rfl
            | false =>
              exfalso
              exact ht_ne (all_zero_masks_eq htl1 htl2 ht1 h2z)
          have hinner :
              ∀ x : Nat, x ∈ List.range N ->
                sumMap (fun a =>
                  indBool ((subProd G (true :: t1) a == b1) && (subProd G (true :: t2) a == b2)))
                  ((tuples N k).map (fun xs => x :: xs)) =
                (N ^ (k - 1)) * indBool (x == b1) := by
            intro x hx
            have hxlt : x < N := List.mem_range.mp hx
            rw [sumMap_map]
            dsimp only [subProd]
            by_cases hxb1 : x = b1
            · subst hxb1
              have hsimp :
                  sumMap (fun xs =>
                    indBool ((G.op x (subProd G t1 xs) == x) &&
                      (G.op x (subProd G t2 xs) == b2)))
                    (tuples N k) =
                  sumMap (fun xs =>
                    indBool (subProd G t2 xs == G.op (G.inv x) b2))
                    (tuples N k) := by
                apply sumMap_congr
                intro xs hxs
                obtain ⟨_, hall⟩ := tuples_all_lt hxs
                rw [subProd_eq_e0_of_zeroMask G t1 xs ht1, G.op_e0_right x hxlt,
                  hleft_solve hxlt (subProd_lt G t2 xs hall) hb2]
                simp
              rw [hsimp,
                erdos_renyi_single_mask_count G k t2 (G.op (G.inv x) b2)
                  htl2 ht2 (G.op_lt _ _ (G.inv_lt x hxlt) hb2)]
              simp [indBool]
            · have hzero :
                  sumMap (fun xs =>
                    indBool ((G.op x (subProd G t1 xs) == b1) &&
                      (G.op x (subProd G t2 xs) == b2)))
                    (tuples N k) =
                  sumMap (fun _ => 0) (tuples N k) := by
                apply sumMap_congr
                intro xs _
                rw [subProd_eq_e0_of_zeroMask G t1 xs ht1, G.op_e0_right x hxlt,
                  beq_false_of_ne hxb1]
                simp [indBool]
              rw [hzero, sumMap_const, Nat.mul_zero, beq_false_of_ne hxb1]
              simp [indBool]
          rw [sumMap_congr hinner, sumMap_mul_left, sumMap_range_eq_single b1 N]
          simp [hb1]

inductive NoRepeats {α : Type} : List α -> Prop where
  | nil : NoRepeats []
  | cons {x : α} {xs : List α} : (∀ y : α, y ∈ xs -> x ≠ y) -> NoRepeats xs -> NoRepeats (x :: xs)

theorem NoRepeats.map {α β : Type} {f : α -> β} (hinj : ∀ x y : α, f x = f y -> x = y) :
    ∀ {xs : List α}, NoRepeats xs -> NoRepeats (xs.map f)
  | [], _ => NoRepeats.nil
  | _ :: _, NoRepeats.cons hnot htail =>
    NoRepeats.cons
      (fun y hy hfy => by
        rw [List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact hnot z hz (hinj _ _ hfy))
      (NoRepeats.map hinj htail)

theorem NoRepeats.append {α : Type} :
    ∀ {xs ys : List α},
      NoRepeats xs -> NoRepeats ys -> (∀ x : α, x ∈ xs -> ∀ y : α, y ∈ ys -> x ≠ y) ->
      NoRepeats (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, NoRepeats.cons hx hxs, hys, hdisj =>
    NoRepeats.cons
      (fun y hy => by
        simp at hy
        rcases hy with h1 | h2
        · exact hx y h1
        · exact hdisj x (List.mem_cons_self ..) y h2)
      (NoRepeats.append hxs hys (fun z hz => hdisj z (List.mem_cons_of_mem x hz)))

theorem NoRepeats.filter {α : Type} (p : α -> Bool) :
    ∀ {xs : List α}, NoRepeats xs -> NoRepeats (xs.filter p)
  | [], _ => NoRepeats.nil
  | x :: xs, NoRepeats.cons hx hxs => by
    cases hp : p x with
    | false =>
      simp [List.filter, hp]
      exact NoRepeats.filter p hxs
    | true =>
      simp [List.filter, hp]
      exact NoRepeats.cons
        (fun y hy => by
          rw [List.mem_filter] at hy
          exact hx y hy.1)
        (NoRepeats.filter p hxs)

theorem masks_length : ∀ k : Nat, (masks k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp [masks, masks_length k, Nat.pow_succ]
    omega

theorem masks_all_len : ∀ (k : Nat) (e : List Bool), e ∈ masks k -> e.length = k
  | 0, e, he => by
    simp [masks] at he
    subst he
    rfl
  | k + 1, e, he => by
    simp [masks] at he
    rcases he with ⟨es, hes, rfl⟩ | ⟨es, hes, rfl⟩
    · simp [masks_all_len k es hes]
    · simp [masks_all_len k es hes]

theorem masks_noRepeats : ∀ k : Nat, NoRepeats (masks k)
  | 0 => NoRepeats.cons (fun _ h => nomatch h) NoRepeats.nil
  | k + 1 => by
    unfold masks
    apply NoRepeats.append
    · exact NoRepeats.map (fun _ _ h => by injection h) (masks_noRepeats k)
    · exact NoRepeats.map (fun _ _ h => by injection h) (masks_noRepeats k)
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨e1, _, rfl⟩ := hx
      obtain ⟨e2, _, rfl⟩ := hy
      injection hxy with hbool _
      contradiction

theorem masks_filter_false_length :
    ∀ k : Nat, ((masks k).filter (fun e => !isNonZeroMask e)).length = 1
  | 0 => rfl
  | k + 1 => by
    unfold masks
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map]
    have htrue :
        (masks k).filter ((fun e => !isNonZeroMask e) ∘ fun es => true :: es) = [] := by
      rw [List.filter_eq_nil_iff]
      intro es _
      simp [isNonZeroMask]
    have hfalse :
        ((masks k).filter ((fun e => !isNonZeroMask e) ∘ fun es => false :: es)) =
          (masks k).filter (fun es => !isNonZeroMask es) := by
      apply List.filter_congr
      intro es _
      simp [isNonZeroMask]
    rw [htrue, hfalse]
    simp [masks_filter_false_length k]

theorem filter_len_add_neg {α : Type} (p : α -> Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    cases hp : p x <;> simp [List.filter, hp]
    · have ih := filter_len_add_neg p xs
      omega
    · have ih := filter_len_add_neg p xs
      omega

theorem pow_two_pos : ∀ k : Nat, 1 <= 2 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have ih := pow_two_pos k
    rw [Nat.pow_succ]
    omega

theorem nzMasks_length (k : Nat) : (nzMasks k).length = 2 ^ k - 1 := by
  unfold nzMasks
  have hpart := filter_len_add_neg isNonZeroMask (masks k)
  rw [masks_filter_false_length k, masks_length k] at hpart
  have hpos := pow_two_pos k
  omega

theorem nzMasks_noRepeats (k : Nat) : NoRepeats (nzMasks k) :=
  NoRepeats.filter isNonZeroMask (masks_noRepeats k)

theorem nzMasks_mem_props {k : Nat} {e : List Bool} (he : e ∈ nzMasks k) :
    e.length = k ∧ isNonZeroMask e = true := by
  unfold nzMasks at he
  rw [List.mem_filter] at he
  exact ⟨masks_all_len k e he.1, he.2⟩

def hitCount {N : Nat} (G : FinGroup N) (k b : Nat) (a : List Nat) : Nat :=
  sumMap (fun e => indBool (subProd G e a == b)) (nzMasks k)

def goodTupleCount {N : Nat} (G : FinGroup N) (k b : Nat) : Nat :=
  countPos (hitCount G k b) (tuples N k)

def badTupleCount {N : Nat} (G : FinGroup N) (k b : Nat) : Nat :=
  countZero (hitCount G k b) (tuples N k)

theorem good_add_bad_eq_pow {N : Nat} (G : FinGroup N) (k b : Nat) :
    goodTupleCount G k b + badTupleCount G k b = N ^ k := by
  unfold goodTupleCount badTupleCount
  rw [countPos_add_countZero, tuples_length]

/-- Erdos-Renyi Exact First Moment Theorem:
    sum_{a in G^k} R_b(a) = (2^k - 1) * N^(k - 1). -/
theorem erdos_renyi_first_moment {N : Nat} (G : FinGroup N) {k b : Nat} (hb : b < N) :
    sumMap (hitCount G k b) (tuples N k) = (2 ^ k - 1) * (N ^ (k - 1)) := by
  unfold hitCount
  rw [sumMap_swap]
  have hinner :
      ∀ e : List Bool, e ∈ nzMasks k ->
        sumMap (fun a => indBool (subProd G e a == b)) (tuples N k) = N ^ (k - 1) := by
    intro e he
    obtain ⟨hlen, hnz⟩ := nzMasks_mem_props he
    exact erdos_renyi_single_mask_count G k e b hlen hnz hb
  rw [sumMap_congr hinner, sumMap_const, nzMasks_length]

theorem sum_sq_indicator_expand {α : Type} (p : α -> Bool) (xs : List α) :
    (sumMap (fun e => indBool (p e)) xs) * (sumMap (fun e => indBool (p e)) xs) =
      sumMap (fun e1 => sumMap (fun e2 => indBool (p e1 && p e2)) xs) xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [sumMap_cons, Nat.add_mul, Nat.mul_add, Nat.mul_add, ih]
    rw [sumMap_cons]
    have hdiag : indBool (p e) * indBool (p e) = indBool (p e && p e) := by
      cases p e <;> rfl
    have hrow :
        indBool (p e) * sumMap (fun e2 => indBool (p e2)) es =
          sumMap (fun e2 => indBool (p e && p e2)) es := by
      rw [← sumMap_mul_left]
      apply sumMap_congr
      intro e2 _
      cases p e <;> cases p e2 <;> rfl
    have hcol :
        (sumMap (fun e1 => indBool (p e1)) es) * indBool (p e) =
          sumMap (fun e1 => indBool (p e1 && p e)) es := by
      rw [Nat.mul_comm, ← sumMap_mul_left]
      apply sumMap_congr
      intro e1 _
      cases p e <;> cases p e1 <;> rfl
    have hsplit :
        sumMap (fun e1 => sumMap (fun e2 => indBool (p e1 && p e2)) (e :: es)) es =
          sumMap (fun e1 => indBool (p e1 && p e)) es +
            sumMap (fun e1 => sumMap (fun e2 => indBool (p e1 && p e2)) es) es := by
      have h1 :
          sumMap (fun e1 => sumMap (fun e2 => indBool (p e1 && p e2)) (e :: es)) es =
            sumMap (fun e1 => indBool (p e1 && p e) +
              sumMap (fun e2 => indBool (p e1 && p e2)) es) es :=
        sumMap_congr (fun _ _ => rfl)
      rw [h1, sumMap_add]
    rw [sumMap_cons, hsplit, hdiag, hrow, hcol]

theorem noRepeats_split_diag_offdiag {α : Type} {xs : List α} (hnr : NoRepeats xs)
    (dVal oVal : Nat) {e1 : α} (he1 : e1 ∈ xs)
    (F : α -> Nat)
    (hdiag : F e1 = dVal)
    (hoff : ∀ e2 : α, e2 ∈ xs -> e1 ≠ e2 -> F e2 = oVal) :
    sumMap F xs = dVal + (xs.length - 1) * oVal := by
  induction hnr with
  | nil => contradiction
  | @cons x xs hx_ne _ ih =>
    rcases List.mem_cons.mp he1 with rfl | hmem
    · rw [sumMap_cons, hdiag]
      have hrest : sumMap F xs = sumMap (fun _ => oVal) xs := by
        apply sumMap_congr
        intro e2 he2
        exact hoff e2 (List.mem_cons_of_mem e1 he2) (hx_ne e2 he2)
      rw [hrest, sumMap_const]
      simp
    · have hne_x : e1 ≠ x := fun h => by
        subst h
        exact hx_ne e1 hmem rfl
      have hlen_pos : 1 <= xs.length := by
        cases xs with
        | nil => contradiction
        | cons _ _ => simp
      rw [sumMap_cons, hoff x (List.mem_cons_self ..) hne_x,
        ih hmem (fun e2 he2 hne => hoff e2 (List.mem_cons_of_mem x he2) hne)]
      have hexp : xs.length * oVal = oVal + (xs.length - 1) * oVal := by
        have hlen1 : 1 + (xs.length - 1) = xs.length := by omega
        calc
          xs.length * oVal = (1 + (xs.length - 1)) * oVal := by rw [hlen1]
          _ = oVal + (xs.length - 1) * oVal := by rw [Nat.add_mul, Nat.one_mul]
      simp [hexp]
      omega

/-- Erdos-Renyi Exact Second Moment Theorem (uniform in k >= 1):
    N * sum_{a in G^k} R_b(a)^2 = (2^k - 1) * N^(k - 1) * (N + 2^k - 2). -/
theorem erdos_renyi_second_moment {N : Nat} (G : FinGroup N) {k b : Nat}
    (hk : 1 <= k) (hb : b < N) :
    N * sumMap (fun a => hitCount G k b a * hitCount G k b a) (tuples N k) =
      (2 ^ k - 1) * (N ^ (k - 1)) * (N + 2 ^ k - 2) := by
  have hsq :
      sumMap (fun a => hitCount G k b a * hitCount G k b a) (tuples N k) =
        sumMap (fun a =>
          sumMap (fun e1 => sumMap (fun e2 =>
            indBool ((subProd G e1 a == b) && (subProd G e2 a == b))) (nzMasks k)) (nzMasks k))
          (tuples N k) := by
    apply sumMap_congr
    intro a _
    unfold hitCount
    exact sum_sq_indicator_expand (fun e => subProd G e a == b) (nzMasks k)
  rw [hsq, sumMap_swap]
  by_cases hk1 : k = 1
  · subst hk1
    have hnz1 : nzMasks 1 = [[true]] := rfl
    rw [hnz1]
    simp only [sumMap, Nat.add_zero]
    have hdiag :
        sumMap (fun a => indBool ((subProd G [true] a == b) && (subProd G [true] a == b)))
          (tuples N 1) =
        sumMap (fun a => indBool (subProd G [true] a == b)) (tuples N 1) :=
      sumMap_congr (fun _ _ => by simp)
    rw [hdiag, erdos_renyi_single_mask_count G 1 [true] b rfl rfl hb]
    simp
  · have hk2 : 2 <= k := by omega
    have hrow :
        ∀ e1 : List Bool, e1 ∈ nzMasks k ->
          sumMap (fun a => sumMap (fun e2 =>
            indBool ((subProd G e1 a == b) && (subProd G e2 a == b))) (nzMasks k)) (tuples N k) =
          N ^ (k - 1) + (2 ^ k - 2) * (N ^ (k - 2)) := by
      intro e1 he1
      rw [sumMap_swap]
      obtain ⟨hl1, hnz1⟩ := nzMasks_mem_props he1
      have hdiag :
          sumMap (fun a => indBool ((subProd G e1 a == b) && (subProd G e1 a == b)))
            (tuples N k) = N ^ (k - 1) := by
        have hs :
            sumMap (fun a => indBool ((subProd G e1 a == b) && (subProd G e1 a == b)))
              (tuples N k) =
            sumMap (fun a => indBool (subProd G e1 a == b)) (tuples N k) :=
          sumMap_congr (fun _ _ => by simp)
        rw [hs]
        exact erdos_renyi_single_mask_count G k e1 b hl1 hnz1 hb
      have hoff :
          ∀ e2 : List Bool, e2 ∈ nzMasks k -> e1 ≠ e2 ->
            sumMap (fun a => indBool ((subProd G e1 a == b) && (subProd G e2 a == b)))
              (tuples N k) = N ^ (k - 2) := by
        intro e2 he2 hne
        obtain ⟨hl2, hnz2⟩ := nzMasks_mem_props he2
        exact erdos_renyi_pairwise_independence G k e1 e2 b b hl1 hl2 hnz1 hnz2 hne hb hb
      have hsplit := noRepeats_split_diag_offdiag (nzMasks_noRepeats k) (N ^ (k - 1)) (N ^ (k - 2))
        he1 (fun e2 => sumMap (fun a =>
          indBool ((subProd G e1 a == b) && (subProd G e2 a == b))) (tuples N k))
        hdiag hoff
      rw [hsplit, nzMasks_length]
      have hsub : (2 ^ k - 1) - 1 = 2 ^ k - 2 := by omega
      rw [hsub]
    rw [sumMap_congr hrow, sumMap_const, nzMasks_length]
    have hpow_step : N * (N ^ (k - 2)) = N ^ (k - 1) := by
      have hk_eq : (k - 2) + 1 = k - 1 := by omega
      calc
        N * (N ^ (k - 2)) = (N ^ (k - 2)) * N := Nat.mul_comm _ _
        _ = N ^ ((k - 2) + 1) := (Nat.pow_succ N (k - 2)).symm
        _ = N ^ (k - 1) := by rw [hk_eq]
    calc
      N * ((2 ^ k - 1) * (N ^ (k - 1) + (2 ^ k - 2) * (N ^ (k - 2))))
          = (2 ^ k - 1) * (N * (N ^ (k - 1) + (2 ^ k - 2) * (N ^ (k - 2)))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm N (2 ^ k - 1), Nat.mul_assoc]
      _ = (2 ^ k - 1) * (N * (N ^ (k - 1)) + (2 ^ k - 2) * (N * (N ^ (k - 2)))) := by
            rw [Nat.mul_add, ← Nat.mul_assoc N (2 ^ k - 2), Nat.mul_comm N (2 ^ k - 2),
              Nat.mul_assoc]
      _ = (2 ^ k - 1) * ((N ^ (k - 1)) * N + (N ^ (k - 1)) * (2 ^ k - 2)) := by
            rw [hpow_step, Nat.mul_comm N (N ^ (k - 1)), Nat.mul_comm (2 ^ k - 2) (N ^ (k - 1))]
      _ = (2 ^ k - 1) * (N ^ (k - 1)) * (N + (2 ^ k - 2)) := by
            rw [← Nat.mul_add, ← Nat.mul_assoc]
      _ = (2 ^ k - 1) * (N ^ (k - 1)) * (N + 2 ^ k - 2) := by
            have h2k : 2 <= 2 ^ k := by
              obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
              have hm1 : 1 <= m := by omega
              obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
              have hr := pow_two_pos r
              simp [Nat.pow_succ]
              omega
            have hadd : N + (2 ^ k - 2) = N + 2 ^ k - 2 := by omega
            rw [hadd]

theorem pow_pos_of_pos {N : Nat} (hN : 0 < N) : ∀ m : Nat, 0 < N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos hN m) hN

/-- Sharp Erdos-Renyi / Paley-Zygmund Hitting Lower Bound:
    (2^k - 1) * N^k <= goodTupleCount G k b * (N + 2^k - 2). -/
theorem erdos_renyi_paley_zygmund_good_lower {N : Nat} (G : FinGroup N) {k b : Nat}
    (hN : 0 < N) (hk : 1 <= k) (hb : b < N) :
    (2 ^ k - 1) * (N ^ k) <= goodTupleCount G k b * (N + 2 ^ k - 2) := by
  have hpz := paley_zygmund_nat (hitCount G k b) (tuples N k)
  have hm1 := erdos_renyi_first_moment G (k := k) hb
  have hm2 := erdos_renyi_second_moment G hk hb
  unfold goodTupleCount
  have hmulN := Nat.mul_le_mul_left N hpz
  rw [hm1] at hmulN
  have hrhs :
      N * (countPos (hitCount G k b) (tuples N k) *
        sumMap (fun x => hitCount G k b x * hitCount G k b x) (tuples N k)) =
      countPos (hitCount G k b) (tuples N k) *
        ((2 ^ k - 1) * (N ^ (k - 1)) * (N + 2 ^ k - 2)) := by
    calc
      N * (countPos (hitCount G k b) (tuples N k) *
          sumMap (fun x => hitCount G k b x * hitCount G k b x) (tuples N k))
          = countPos (hitCount G k b) (tuples N k) *
              (N * sumMap (fun x => hitCount G k b x * hitCount G k b x) (tuples N k)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm N _, Nat.mul_assoc]
      _ = countPos (hitCount G k b) (tuples N k) *
            ((2 ^ k - 1) * (N ^ (k - 1)) * (N + 2 ^ k - 2)) := by
            rw [hm2]
  rw [hrhs] at hmulN
  let factor := (2 ^ k - 1) * (N ^ (k - 1))
  have hfactor_def : (2 ^ k - 1) * (N ^ (k - 1)) = factor := rfl
  have h2k_pos : 2 <= 2 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm := pow_two_pos m
    rw [Nat.pow_succ]
    omega
  have hf_pos : 0 < factor :=
    Nat.mul_pos (by omega) (pow_pos_of_pos hN (k - 1))
  have hlhs :
      N * (factor * factor) = factor * ((2 ^ k - 1) * (N ^ k)) := by
    have hpow : (N ^ (k - 1)) * N = N ^ k := by
      have hk_eq : (k - 1) + 1 = k := by omega
      calc
        (N ^ (k - 1)) * N = N ^ ((k - 1) + 1) := (Nat.pow_succ N (k - 1)).symm
        _ = N ^ k := by rw [hk_eq]
    have hstep1 : N * (factor * factor) = (N * factor) * factor :=
      (Nat.mul_assoc N factor factor).symm
    have hstep2 : (N * factor) * factor = (factor * N) * factor := by
      rw [Nat.mul_comm N factor]
    have hstep3 : (factor * N) * factor = factor * (factor * N) := by
      rw [Nat.mul_comm (factor * N) factor]
    have hstep4 : factor * N = (2 ^ k - 1) * ((N ^ (k - 1)) * N) :=
      Nat.mul_assoc (2 ^ k - 1) (N ^ (k - 1)) N
    rw [hstep1, hstep2, hstep3, hstep4, hpow]
  have hrhs2 :
      countPos (hitCount G k b) (tuples N k) * (factor * (N + 2 ^ k - 2)) =
        factor * (countPos (hitCount G k b) (tuples N k) * (N + 2 ^ k - 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ factor, Nat.mul_assoc]
  rw [hfactor_def] at hmulN
  rw [hlhs, hrhs2] at hmulN
  exact Nat.le_of_mul_le_mul_left hmulN hf_pos

/-- Sharp Erdos-Renyi / Paley-Zygmund Miss Upper Bound:
    badTupleCount G k b * (N + 2^k - 2) <= (N - 1) * N^k. -/
theorem erdos_renyi_paley_zygmund_bad_upper {N : Nat} (G : FinGroup N) {k b : Nat}
    (hN : 0 < N) (hk : 1 <= k) (hb : b < N) :
    badTupleCount G k b * (N + 2 ^ k - 2) <= (N - 1) * (N ^ k) := by
  have hgood := erdos_renyi_paley_zygmund_good_lower G hN hk hb
  have hpart := good_add_bad_eq_pow G k b
  have h2k : 2 <= 2 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm := pow_two_pos m
    rw [Nat.pow_succ]
    omega
  have hsum :
      goodTupleCount G k b * (N + 2 ^ k - 2) + badTupleCount G k b * (N + 2 ^ k - 2) =
        (N ^ k) * (N + 2 ^ k - 2) := by
    rw [← Nat.add_mul, hpart]
  have hsplit :
      (N ^ k) * (N + 2 ^ k - 2) = (2 ^ k - 1) * (N ^ k) + (N - 1) * (N ^ k) := by
    rw [← Nat.add_mul, Nat.mul_comm]
    have hcoeff : (2 ^ k - 1) + (N - 1) = N + 2 ^ k - 2 := by omega
    rw [hcoeff]
  omega

/-- Exact Nat identity proving (N - 1) * 2^k <= N * (N + 2^k - 2) for all N >= 1, k >= 1. -/
theorem erdos_renyi_h1_algebraic_identity (N k : Nat) (hN : 1 <= N) (hk : 1 <= k) :
    (N - 1) * (2 ^ k) + (N - 1) * (N - 1) + (2 ^ k - 1) = N * (N + 2 ^ k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h2k : 2 <= 2 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj := pow_two_pos j
    rw [Nat.pow_succ]
    omega
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ k = t + 2 := ⟨2 ^ k - 2, by omega⟩
  rw [ht]
  have h1 : (m + 1 - 1) = m := by omega
  have h2 : (m + 1 + (t + 2) - 2) = m + t + 1 := by omega
  have h3 : (t + 2 - 1) = t + 1 := by omega
  rw [h1, h2, h3]
  calc
    m * (t + 2) + m * m + (t + 1)
        = (m * t + 2 * m) + m * m + (t + 1) := by
          rw [Nat.mul_add, Nat.mul_comm m 2]
    _ = (m * m + m * t + m) + (m + t + 1) := by omega
    _ = m * (m + t + 1) + 1 * (m + t + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    _ = (m + 1) * (m + t + 1) := (Nat.add_mul m 1 (m + t + 1)).symm

/-- Unconditional Nat form of Left to Solve reduction hypothesis H1 (bad-tuple bound):
    badTupleCount G k b * 2^k <= N * N^k. -/
theorem erdos_renyi_h1_bad_bound {N : Nat} (G : FinGroup N) {k b : Nat}
    (hN : 1 <= N) (hk : 1 <= k) (hb : b < N) :
    badTupleCount G k b * (2 ^ k) <= N * (N ^ k) := by
  have hbad := erdos_renyi_paley_zygmund_bad_upper G hN hk hb
  have hid := erdos_renyi_h1_algebraic_identity N k hN hk
  have hle_coeff : (N - 1) * (2 ^ k) <= N * (N + 2 ^ k - 2) := by omega
  have h2k : 2 <= 2 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj := pow_two_pos j
    rw [Nat.pow_succ]
    omega
  have hdenom_pos : 0 < N + 2 ^ k - 2 := by omega
  have hscaled :
      (badTupleCount G k b * (2 ^ k)) * (N + 2 ^ k - 2) <=
        (N * (N ^ k)) * (N + 2 ^ k - 2) := by
    calc
      (badTupleCount G k b * (2 ^ k)) * (N + 2 ^ k - 2)
          = (badTupleCount G k b * (N + 2 ^ k - 2)) * (2 ^ k) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k) _, ← Nat.mul_assoc]
      _ <= ((N - 1) * (N ^ k)) * (2 ^ k) :=
            Nat.mul_le_mul_right (2 ^ k) hbad
      _ = ((N - 1) * (2 ^ k)) * (N ^ k) := by
            rw [Nat.mul_assoc, Nat.mul_comm (N ^ k) (2 ^ k), ← Nat.mul_assoc]
      _ <= (N * (N + 2 ^ k - 2)) * (N ^ k) :=
            Nat.mul_le_mul_right (N ^ k) hle_coeff
      _ = (N * (N ^ k)) * (N + 2 ^ k - 2) := by
            rw [Nat.mul_assoc, Nat.mul_comm (N + 2 ^ k - 2) (N ^ k), ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hscaled hdenom_pos

/-- Unconditional Nat form of Left to Solve reduction hypothesis H1 (good-tuple bound):
    (2^k - N) * N^k <= goodTupleCount G k b * 2^k, corresponding to
    (1 - phi(m) / 2^k) * phi(m)^k <= #{good k-tuples in ((Z/mZ)^x)^k}. -/
theorem erdos_renyi_h1_good_bound {N : Nat} (G : FinGroup N) {k b : Nat}
    (hN : 1 <= N) (hk : 1 <= k) (hb : b < N) :
    (2 ^ k - N) * (N ^ k) <= goodTupleCount G k b * (2 ^ k) := by
  by_cases hcmp : N <= 2 ^ k
  · have hbad := erdos_renyi_h1_bad_bound G hN hk hb
    have hpart := good_add_bad_eq_pow G k b
    have htot :
        goodTupleCount G k b * (2 ^ k) + badTupleCount G k b * (2 ^ k) =
          (N ^ k) * (2 ^ k) := by
      rw [← Nat.add_mul, hpart]
    have hsplit : (2 ^ k - N) * (N ^ k) + N * (N ^ k) = (N ^ k) * (2 ^ k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hcmp, Nat.mul_comm]
    omega
  · have hsub : 2 ^ k - N = 0 := by omega
    rw [hsub, Nat.zero_mul]
    exact Nat.zero_le _

/-! ## Section 5: Exact Divisibility Counting, Chebyshev Concentration, and Master Horizon Bound -/

def distNat (x y : Nat) : Nat := (x - y) + (y - x)

theorem distNat_self (x : Nat) : distNat x x = 0 := by
  unfold distNat
  omega

theorem distNat_comm (x y : Nat) : distNat x y = distNat y x := by
  unfold distNat
  omega

theorem countRange_eq_sumMap_ind (P : Nat -> Bool) :
    ∀ N : Nat, countRange P N = sumMap (fun n => indBool (P n)) (List.range N)
  | 0 => rfl
  | n + 1 => by
    rw [countRange_succ, sumMap_range_succ, countRange_eq_sumMap_ind P n]
    rfl

/-- Constructive Chebyshev concentration inequality in Nat on any finite sample space xs:
    Delta^2 * #{x in xs : |g(x) - M| >= Delta} <= sum_{x in xs} |g(x) - M|^2. -/
theorem chebyshev_distNat_bound {α : Type} (g : α -> Nat) (M Delta : Nat) :
    ∀ xs : List α,
      (Delta * Delta) * sumMap (fun x => indBool (decide (Delta <= distNat (g x) M))) xs <=
        sumMap (fun x => distNat (g x) M * distNat (g x) M) xs
  | [] => by simp [sumMap]
  | x :: xs => by
    rw [sumMap_cons, sumMap_cons, Nat.mul_add]
    have ih := chebyshev_distNat_bound g M Delta xs
    have hhead :
        (Delta * Delta) * indBool (decide (Delta <= distNat (g x) M)) <=
          distNat (g x) M * distNat (g x) M := by
      by_cases h : Delta <= distNat (g x) M
      · simp [indBool, h]
        exact Nat.mul_le_mul h h
      · simp [indBool, h]
    omega

private theorem countMultiples_within_period (d : Nat) :
    ∀ k : Nat, k <= d -> countRange (fun r => r % d == 0) k = (if 0 < k then 1 else 0)
  | 0, _ => rfl
  | 1, hk => by
    have hd : 0 < d := by omega
    simp [countRange]
  | k + 2, hk => by
    rw [countRange_succ, countMultiples_within_period d (k + 1) (by omega)]
    have hlt : k + 1 < d := by omega
    have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hlt
    have hne : ((k + 1) % d == 0) = false := by
      rw [hmod]
      rfl
    rw [hne]
    simp

/-- Exact periodic divisibility count: for d > 0 dividing L, #{r < L : d | r} = L / d. -/
theorem countMultiples_exact {d L : Nat} (hd : 0 < d) (hdL : L % d = 0) :
    countRange (fun r => r % d == 0) L = L / d := by
  have hper : ∀ n : Nat, ((n + d) % d == 0) = (n % d == 0) :=
    fun n => mod_add_period_eq_zero n d d (Nat.mod_self d)
  have hone : countRange (fun r => r % d == 0) d = 1 := by
    rw [countMultiples_within_period d d (Nat.le_refl d)]
    simp [hd]
  rw [countRange_div_mod hper L, hdL, hone, Nat.mul_one]
  simp [countRange]

private theorem countRange_or_le (P Q : Nat -> Bool) :
    ∀ N : Nat,
      countRange (fun r => P r || Q r) N <= countRange P N + countRange Q N
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [countRange_succ]
    have ih := countRange_or_le P Q n
    cases P n <;> cases Q n <;> simp <;> omega

/-- Union bound on sets of multiples over Z/LZ (used both for F2 residue collisions
    and for bounding the single-prime Turan-Kubilius decoy). -/
theorem union_multiples_upper (L : Nat) :
    ∀ ds : List Nat,
      (∀ d : Nat, d ∈ ds -> 0 < d ∧ L % d = 0) ->
      countRange (fun r => ds.any (fun d => r % d == 0)) L <=
        sumMap (fun d => L / d) ds
  | [], _ => by
    have hzero : countRange (fun _ => false) L = 0 := by
      rw [countRange_eq_sumMap_ind]
      rw [sumMap_const]
      simp [indBool]
    simpa [sumMap] using Nat.le_of_eq hzero
  | d :: ds, hds => by
    obtain ⟨hd_pos, hd_dvd⟩ := hds d (List.mem_cons_self ..)
    have ih := union_multiples_upper L ds (fun d1 hd1 => hds d1 (List.mem_cons_of_mem d hd1))
    rw [sumMap_cons, ← countMultiples_exact hd_pos hd_dvd]
    have hstep := countRange_or_le (fun r => r % d == 0) (fun r => ds.any (fun d1 => r % d1 == 0)) L
    simp only [List.any_cons]
    omega

private theorem three_failure_prefix_cover (W inF1 inF2 inF3 : Nat -> Bool) (L : Nat)
    (hcover : ∀ r : Nat, r < L ->
      inF1 r = false -> inF2 r = false -> inF3 r = false -> W r = true) :
    ∀ n : Nat, n <= L ->
      n <= countRange W n + countRange inF1 n + countRange inF2 n + countRange inF3 n
  | 0, _ => Nat.le_refl 0
  | n + 1, hn => by
    have ih := three_failure_prefix_cover W inF1 inF2 inF3 L hcover n (by omega)
    simp only [countRange_succ]
    cases h1 : inF1 n with
    | true => simp; omega
    | false =>
      cases h2 : inF2 n with
      | true => simp; omega
      | false =>
        cases h3 : inF3 n with
        | true => simp; omega
        | false =>
          have hw := hcover n hn h1 h2 h3
          rw [hw]
          simp
          omega

/-- Master Three-Failure Covering Theorem on Z/LZ:
    If every residue r < L outside failure events F1 (prime-count deviation),
    F2 (residue collision mod m), and F3 (subset-product miss in (Z/mZ)^x) has a good divisor,
    then L <= hits(L) + |F1| + |F2| + |F3|. -/
theorem master_three_failure_covering_bound (m B L : Nat)
    (inF1 inF2 inF3 : Nat -> Bool)
    (hcover : ∀ r : Nat, r < L ->
      inF1 r = false -> inF2 r = false -> inF3 r = false ->
      hasGoodDivisor m B r = true) :
    L <= countRange (hasGoodDivisor m B) L +
      countRange inF1 L + countRange inF2 L + countRange inF3 L :=
  three_failure_prefix_cover (hasGoodDivisor m B) inF1 inF2 inF3 L hcover L (Nat.le_refl L)

/-- Master Arbitrary-Horizon Density Lower Bound:
    Combines a periodic witness subfamily W (period L > 0, W(n) -> hasGoodDivisor m B n)
    and its 3-failure decomposition on [0, L) to bound countRange (hasGoodDivisor m B) N
    from below across EVERY finite horizon N >= 0. -/
theorem master_horizon_density_lower_bound (m B L N : Nat) (hL : 0 < L)
    (W inF1 inF2 inF3 : Nat -> Bool)
    (hW_per : ∀ n : Nat, W (n + L) = W n)
    (hW_sub : ∀ n : Nat, W n = true -> hasGoodDivisor m B n = true)
    (hW_cover : ∀ r : Nat, r < L ->
      inF1 r = false -> inF2 r = false -> inF3 r = false -> W r = true) :
    N * (L - (countRange inF1 L + countRange inF2 L + countRange inF3 L)) <=
      L * countRange (hasGoodDivisor m B) N + L * L := by
  have hW_L := three_failure_prefix_cover W inF1 inF2 inF3 L hW_cover L (Nat.le_refl L)
  have hsub_le :
      L - (countRange inF1 L + countRange inF2 L + countRange inF3 L) <= countRange W L := by
    omega
  have hper_lb := periodic_partial_lower hL hW_per N
  have hWL_le_L : countRange W L <= L := countRange_le W L
  have hWN_le_good : countRange W N <= countRange (hasGoodDivisor m B) N :=
    countRange_mono hW_sub N
  calc
    N * (L - (countRange inF1 L + countRange inF2 L + countRange inF3 L))
        <= N * countRange W L := Nat.mul_le_mul_left N hsub_le
    _ <= L * countRange W N + L * countRange W L := hper_lb
    _ <= L * countRange (hasGoodDivisor m B) N + L * L :=
          Nat.add_le_add (Nat.mul_le_mul_left L hWN_le_good) (Nat.mul_le_mul_left L hWL_le_L)


/-- CRT Pairwise Coprime Divisibility Equivalence:
    When gcd(p, q) = 1, (r % (p * q) == 0) equals ((r % p == 0) && (r % q == 0)). -/
theorem crt_coprime_mod_mul_eq_zero {p q : Nat} (hcop : Nat.Coprime p q) (r : Nat) :
    (r % (p * q) == 0) = ((r % p == 0) && (r % q == 0)) := by
  by_cases hpq : r % (p * q) == 0
  · have hdvd : p * q ∣ r := (Nat.dvd_iff_mod_eq_zero).mpr (beq_iff_eq.mp hpq)
    have hdp : p ∣ r := Nat.dvd_trans (Nat.dvd_mul_right p q) hdvd
    have hdq : q ∣ r := Nat.dvd_trans (Nat.dvd_mul_left q p) hdvd
    have hmp : (r % p == 0) = true := beq_iff_eq.mpr ((Nat.dvd_iff_mod_eq_zero).mp hdp)
    have hmq : (r % q == 0) = true := beq_iff_eq.mpr ((Nat.dvd_iff_mod_eq_zero).mp hdq)
    rw [hpq, hmp, hmq]
    rfl
  · have hnot : ¬ (p * q ∣ r) := by
      intro hdvd
      have hm : (r % (p * q) == 0) = true := beq_iff_eq.mpr ((Nat.dvd_iff_mod_eq_zero).mp hdvd)
      exact hpq hm
    have hfalse_lhs : (r % (p * q) == 0) = false := by
      cases h : (r % (p * q) == 0) with
      | false => rfl
      | true => exfalso; exact hpq h
    have hfalse_rhs : ((r % p == 0) && (r % q == 0)) = false := by
      cases hp : (r % p == 0) with
      | false => rfl
      | true =>
        cases hq : (r % q == 0) with
        | false => rfl
        | true =>
          exfalso
          have hdp : p ∣ r := (Nat.dvd_iff_mod_eq_zero).mpr (beq_iff_eq.mp hp)
          have hdq : q ∣ r := (Nat.dvd_iff_mod_eq_zero).mpr (beq_iff_eq.mp hq)
          exact hnot (hcop.mul_dvd_of_dvd_of_dvd hdp hdq)
    rw [hfalse_lhs, hfalse_rhs]

/-- Exact CRT Pairwise Divisibility Independence on Z/LZ:
    For coprime p, q > 0 with (p * q) | L, #{r < L : p | r and q | r} = L / (p * q). -/
theorem countPairMultiples_coprime_exact {p q L : Nat}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hdvdL : L % (p * q) = 0) :
    countRange (fun r => (r % p == 0) && (r % q == 0)) L = L / (p * q) := by
  have hcongr :
      countRange (fun r => (r % p == 0) && (r % q == 0)) L =
        countRange (fun r => r % (p * q) == 0) L :=
    countRange_congr (fun r => (crt_coprime_mod_mul_eq_zero hcop r).symm) L
  rw [hcongr]
  exact countMultiples_exact (Nat.mul_pos hp hq) hdvdL

def listProd : List Nat -> Nat
  | [] => 1
  | x :: xs => x * listProd xs

inductive PairwiseCoprime : List Nat -> Prop where
  | nil : PairwiseCoprime []
  | cons {p : Nat} {ps : List Nat} :
      (∀ q : Nat, q ∈ ps -> Nat.Coprime p q) -> PairwiseCoprime ps -> PairwiseCoprime (p :: ps)

theorem coprime_listProd_of_all {p : Nat} :
    ∀ {ps : List Nat}, (∀ q : Nat, q ∈ ps -> Nat.Coprime p q) -> Nat.Coprime p (listProd ps)
  | [], _ => Nat.coprime_one_right p
  | q :: _, hall =>
    Nat.Coprime.mul_right (hall q (List.mem_cons_self ..))
      (coprime_listProd_of_all (fun z hz => hall z (List.mem_cons_of_mem q hz)))

/-- Why distinct dividing primes yield a dividing subset product (contrasting NC8):
    If ps is pairwise coprime and every p in ps divides n, then listProd ps divides n. -/
theorem pairwise_coprime_listProd_dvd {n : Nat} :
    ∀ {ps : List Nat}, PairwiseCoprime ps -> (∀ p : Nat, p ∈ ps -> p ∣ n) -> listProd ps ∣ n
  | [], _, _ => Nat.one_dvd n
  | p :: ps, PairwiseCoprime.cons hcop htail, hdvd => by
    unfold listProd
    have hp_dvd : p ∣ n := hdvd p (List.mem_cons_self ..)
    have hps_dvd : listProd ps ∣ n :=
      pairwise_coprime_listProd_dvd htail (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    exact (coprime_listProd_of_all hcop).mul_dvd_of_dvd_of_dvd hp_dvd hps_dvd

def omegaList (ps : List Nat) (r : Nat) : Nat :=
  sumMap (fun p => indBool (r % p == 0)) ps

/-- Exact Turan Prime-Divisor First Moment Identity over Z/LZ:
    sum_{r < L} omega_{ps}(r) = sum_{p in ps} (L / p). -/
theorem turan_omega_first_moment_exact (L : Nat) (ps : List Nat)
    (hps : ∀ p : Nat, p ∈ ps -> 0 < p ∧ L % p = 0) :
    sumMap (omegaList ps) (List.range L) = sumMap (fun p => L / p) ps := by
  unfold omegaList
  rw [sumMap_swap]
  apply sumMap_congr
  intro p hp
  obtain ⟨hp_pos, hp_dvd⟩ := hps p hp
  rw [← countRange_eq_sumMap_ind]
  exact countMultiples_exact hp_pos hp_dvd

end Erdos697HallSupercriticalCore
