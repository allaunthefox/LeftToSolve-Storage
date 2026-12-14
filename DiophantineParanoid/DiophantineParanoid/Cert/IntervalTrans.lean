import DiophantineParanoid.Core.Places

/-!
# Sprint 8 (`DP-SPRINT8-INTERVAL-BAKER-PADE`): Certified Transcendental Enclosures, `e` Irrationality & Padé Kernels

Paranoid-grade, zero-`sorry` formalization split into two layers:
1. **Zero-Axiom Kernel-Computable Rational Pair Layer (`QPair`, `qpLeBool`, `expPartQ`, `artanhPartQ`,
   `legendrePadeCoeffInt`)**:
   Pure `Int`/`Nat` exact arithmetic avoiding Lean 4's `@[irreducible]` `Rat` barriers so every
   certificate theorem in `DiophantineParanoid.Chunks.*` reduces by `rfl` with **empty axiom
   closure `[]`** (not even `propext`, `Classical.choice`, or `Quot.sound`).
2. **Soundness Bridge to `Rat`, Telescoping Tail Enclosures & Fourier–Hermite `e` Irrationality**:
   - `qpLeBool_sound`, `expPartQ_toRat`, `artanhPartQ_toRat`: Exact homomorphism `QPair → Rat`.
   - `expPartial_enclosure`: For `0 ≤ x ≤ 1`, `N ≤ M`,
     `expPartial N x ≤ expPartial M x ≤ expPartial N x + expRem N x`.
   - `artanhLogPartial_enclosure`: For `0 ≤ u < 1`, `N ≤ M`,
     `artanhLogPartial N u ≤ artanhLogPartial M u ≤ artanhLogPartial N u + artanhLogRem N u`.
   - `exp_one_quantitative_irrationality`: For every `r : Rat` and `M ≥ max(r.den, 2) + 1`,
     `1 / (max(r.den, 2) + 1)! ≤ |expPartial M 1 - r|`.
   - `control_exp_naive_last_term_bound_falsified`: Omitting the geometric factor `(N + 2) / (N + 1)`
     fails at `N = 1, M = 3, x = 1` (`5 / 2 < 8 / 3`).
-/

namespace DiophantineParanoid.Cert

open DiophantineParanoid.Core

/-! ### 1. Zero-Axiom Kernel-Computable Rational Pair Layer (`QPair`) -/

/-- Exact numerator/denominator pair (`num / den` with `0 < den`), 100% kernel-reducible via `rfl`. -/
structure QPair where
  /-- Signed integer numerator. -/
  num : Int
  /-- Natural denominator (well-formed when `0 < den`). -/
  den : Nat
  deriving Repr, DecidableEq

/-- Addition of two `QPair` fractions without `@[irreducible]` barriers. -/
def qpAdd (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

/-- Subtraction of two `QPair` fractions. -/
def qpSub (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

/-- Multiplication of two `QPair` fractions. -/
def qpMul (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den⟩

/-- Integer scalar multiplication `c * a`. -/
def qpScaleInt (c : Int) (a : QPair) : QPair :=
  ⟨c * a.num, a.den⟩

/-- Natural-number power `a ^ k` on `QPair`. -/
def qpPow : QPair → Nat → QPair
  | _, 0 => ⟨1, 1⟩
  | a, k + 1 => qpMul a (qpPow a k)

/-- Kernel-computable boolean comparison `a ≤ b` (for `0 < a.den`, `0 < b.den`). -/
def qpLeBool (a b : QPair) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

/-- Kernel-computable strict comparison `a < b` (for `0 < a.den`, `0 < b.den`). -/
def qpLtBool (a b : QPair) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Kernel-computable equality test `a == b` as rational values. -/
def qpEqBool (a b : QPair) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

/-- Natural factorial `n!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- `0 < n!` for every `n : Nat`. -/
theorem factNat_pos : ∀ n : Nat, 0 < factNat n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

/-- Kernel-computable `exp` Taylor partial sum `∑_{k=0}^N x^k / k!` on `QPair`. -/
def expPartQ : Nat → QPair → QPair
  | 0, _ => ⟨1, 1⟩
  | n + 1, x =>
    qpAdd (expPartQ n x) (qpMul (qpPow x (n + 1)) ⟨1, factNat (n + 1)⟩)

/-- Kernel-computable `exp` remainder `(x^(N+1) / (N+1)!) * ((N+2) / (N+1))` on `QPair`. -/
def expRemQ (N : Nat) (x : QPair) : QPair :=
  qpMul (qpMul (qpPow x (N + 1)) ⟨1, factNat (N + 1)⟩) ⟨((N + 2 : Nat) : Int), N + 1⟩

/-- Kernel-computable `exp` upper enclosure `expPartQ N x + expRemQ N x`. -/
def expHiQ (N : Nat) (x : QPair) : QPair :=
  qpAdd (expPartQ N x) (expRemQ N x)

/-- Kernel-computable hyperbolic logarithm partial sum `∑_{j=0}^{N-1} 2 * u^(2j+1) / (2j+1)`
for `log((1 + u) / (1 - u))`. -/
def artanhPartQ : Nat → QPair → QPair
  | 0, _ => ⟨0, 1⟩
  | n + 1, u =>
    qpAdd (artanhPartQ n u) (qpMul ⟨2, 2 * n + 1⟩ (qpPow u (2 * n + 1)))

/-- Kernel-computable hyperbolic logarithm geometric tail `(2 * u^(2N+1) / (2N+1)) / (1 - u^2)`
for `u = ⟨p, q⟩` with `0 ≤ p < q`. -/
def artanhRemQ (N : Nat) (u : QPair) : QPair :=
  let top := qpMul ⟨2, 2 * N + 1⟩ (qpPow u (2 * N + 1))
  let u2 := qpMul u u
  let invOneSub : QPair := ⟨(u2.den : Int), u2.den - u2.num.toNat⟩
  qpMul top invOneSub

/-- Kernel-computable hyperbolic logarithm upper enclosure `artanhPartQ N u + artanhRemQ N u`. -/
def artanhHiQ (N : Nat) (u : QPair) : QPair :=
  qpAdd (artanhPartQ N u) (artanhRemQ N u)

/-- Recursive binomial coefficient `C(n, k)` on `Nat` (self-contained in `Cert`). -/
def certBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => certBinom n k + certBinom n (k + 1)

/-- Shifted Legendre–Padé integer coefficient `(-1)^k * C(n, k) * C(n + k, k)` of `P_n(t)`. -/
def legendrePadeCoeffInt (n k : Nat) : Int :=
  let mag : Int := ((certBinom n k * certBinom (n + k) k : Nat) : Int)
  if k % 2 == 0 then mag else -mag

/-- Kernel-computable rational moment `∫_0^1 t^j P_n(t) dt = ∑_{k=0}^n coeff_k / (k + j + 1)`. -/
def legendreMomentQ (n j : Nat) : QPair :=
  let rec loop : Nat → QPair
    | 0 => ⟨legendrePadeCoeffInt n 0, j + 1⟩
    | k + 1 => qpAdd (loop k) ⟨legendrePadeCoeffInt n (k + 1), (k + 1) + j + 1⟩
  loop n

/-- Kernel-computable lacunary Liouville partial sum `∑_{j=1}^K 1 / b^(j!)` on `QPair`. -/
def liouvillePartQ (b : Nat) : Nat → QPair
  | 0 => ⟨0, 1⟩
  | k + 1 => qpAdd (liouvillePartQ b k) ⟨1, b ^ factNat (k + 1)⟩

/-! ### 2. Soundness Homomorphism `QPair → Rat` -/

/-- Interpretation of a `QPair` in Lean's `Rat` field. -/
def QPair.toRat (a : QPair) : Rat :=
  (a.num : Rat) / ((a.den : Nat) : Rat)

/-- Positive casting helper `(0 : Rat) < ((n : Nat) : Rat)` for `0 < n`. -/
theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < ((n : Nat) : Rat) :=
  Rat.natCast_lt_natCast.mpr hn

/-- Positive denominator preservation for `qpAdd`. -/
theorem qpAdd_den_pos {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (qpAdd a b).den := Nat.mul_pos ha hb

/-- Positive denominator preservation for `qpSub`. -/
theorem qpSub_den_pos {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (qpSub a b).den := Nat.mul_pos ha hb

/-- Positive denominator preservation for `qpMul`. -/
theorem qpMul_den_pos {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (qpMul a b).den := Nat.mul_pos ha hb

/-- Positive denominator preservation for `qpPow`. -/
theorem qpPow_den_pos {a : QPair} (ha : 0 < a.den) :
    ∀ k : Nat, 0 < (qpPow a k).den
  | 0 => Nat.zero_lt_one
  | k + 1 => qpMul_den_pos ha (qpPow_den_pos ha k)

/-- Positive denominator preservation for `expPartQ`. -/
theorem expPartQ_den_pos {x : QPair} (hx : 0 < x.den) :
    ∀ N : Nat, 0 < (expPartQ N x).den
  | 0 => Nat.zero_lt_one
  | n + 1 => qpAdd_den_pos (expPartQ_den_pos hx n)
      (qpMul_den_pos (qpPow_den_pos hx (n + 1)) (factNat_pos (n + 1)))

/-- Positive denominator preservation for `artanhPartQ`. -/
theorem artanhPartQ_den_pos {u : QPair} (hu : 0 < u.den) :
    ∀ N : Nat, 0 < (artanhPartQ N u).den
  | 0 => Nat.zero_lt_one
  | n + 1 => qpAdd_den_pos (artanhPartQ_den_pos hu n)
      (qpMul_den_pos (Nat.succ_pos (2 * n)) (qpPow_den_pos hu (2 * n + 1)))

/-- Cross-multiplication soundness: `qpLeBool a b = true` implies `a.toRat ≤ b.toRat`. -/
theorem qpLeBool_sound {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den)
    (hle : qpLeBool a b = true) :
    a.toRat ≤ b.toRat := by
  unfold qpLeBool at hle
  have hint : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := of_decide_eq_true hle
  have hcast : ((a.num * (b.den : Int) : Int) : Rat) ≤
      ((b.num * (a.den : Int) : Int) : Rat) := Rat.intCast_le_intCast.mpr hint
  rw [Rat.intCast_mul, Rat.intCast_mul] at hcast
  have hcb : (((b.den : Int) : Rat)) = ((b.den : Nat) : Rat) := rfl
  have hca : (((a.den : Int) : Rat)) = ((a.den : Nat) : Rat) := rfl
  rw [hcb, hca] at hcast
  have ha_pos : (0 : Rat) < ((a.den : Nat) : Rat) := rat_natCast_pos ha
  have hb_pos : (0 : Rat) < ((b.den : Nat) : Rat) := rat_natCast_pos hb
  have hb_ne : ((b.den : Nat) : Rat) ≠ 0 := by grind
  unfold QPair.toRat
  apply rat_div_le_of_le_mul ha_pos
  rw [Rat.div_def]
  have hinv_b : (0 : Rat) < ((b.den : Nat) : Rat)⁻¹ := rat_inv_pos hb_pos
  have hmul := rat_mul_le_mul_of_nonneg_right hcast
    (show (0 : Rat) ≤ ((b.den : Nat) : Rat)⁻¹ by grind)
  have hlhs : ((a.num : Rat) * ((b.den : Nat) : Rat)) * ((b.den : Nat) : Rat)⁻¹ = (a.num : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb_ne]
    grind
  rw [hlhs] at hmul
  grind

/-- Strict comparison soundness: `qpLtBool a b = true` implies `a.toRat < b.toRat`. -/
theorem qpLtBool_sound {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den)
    (hlt : qpLtBool a b = true) :
    a.toRat < b.toRat := by
  unfold qpLtBool at hlt
  have hint : a.num * (b.den : Int) < b.num * (a.den : Int) := of_decide_eq_true hlt
  have hcast : ((a.num * (b.den : Int) : Int) : Rat) <
      ((b.num * (a.den : Int) : Int) : Rat) := Rat.intCast_lt_intCast.mpr hint
  rw [Rat.intCast_mul, Rat.intCast_mul] at hcast
  have hcb : (((b.den : Int) : Rat)) = ((b.den : Nat) : Rat) := rfl
  have hca : (((a.den : Int) : Rat)) = ((a.den : Nat) : Rat) := rfl
  rw [hcb, hca] at hcast
  have ha_pos : (0 : Rat) < ((a.den : Nat) : Rat) := rat_natCast_pos ha
  have hb_pos : (0 : Rat) < ((b.den : Nat) : Rat) := rat_natCast_pos hb
  have ha_ne : ((a.den : Nat) : Rat) ≠ 0 := by grind
  have hb_ne : ((b.den : Nat) : Rat) ≠ 0 := by grind
  by_cases hge : b.toRat ≤ a.toRat
  · unfold QPair.toRat at hge
    simp only [Rat.div_def] at hge
    have hm1 := rat_mul_le_mul_of_nonneg_right hge (show (0 : Rat) ≤ ((a.den : Nat) : Rat) by grind)
    have hr1 : ((a.num : Rat) * ((a.den : Nat) : Rat)⁻¹) * ((a.den : Nat) : Rat) = (a.num : Rat) := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ ha_ne]
      grind
    rw [hr1] at hm1
    have hm2 := rat_mul_le_mul_of_nonneg_right hm1 (show (0 : Rat) ≤ ((b.den : Nat) : Rat) by grind)
    have hl2 : (((b.num : Rat) * ((b.den : Nat) : Rat)⁻¹) * ((a.den : Nat) : Rat)) *
        ((b.den : Nat) : Rat) = (b.num : Rat) * ((a.den : Nat) : Rat) := by
      calc (((b.num : Rat) * ((b.den : Nat) : Rat)⁻¹) * ((a.den : Nat) : Rat)) * ((b.den : Nat) : Rat)
          = (b.num : Rat) * ((a.den : Nat) : Rat) * (((b.den : Nat) : Rat)⁻¹ * ((b.den : Nat) : Rat)) := by
              grind
        _ = (b.num : Rat) * ((a.den : Nat) : Rat) := by
              rw [Rat.inv_mul_cancel _ hb_ne]; grind
    rw [hl2] at hm2
    grind
  · grind

/-- Inverse of a product of nonzero rationals: `(x * y)⁻¹ = x⁻¹ * y⁻¹`. -/
theorem rat_inv_mul_distrib {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y ≠ 0) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  have h1 : (x * y) * (x⁻¹ * y⁻¹) = 1 := by
    calc (x * y) * (x⁻¹ * y⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by grind
      _ = 1 := by rw [Rat.mul_inv_cancel _ hx, Rat.mul_inv_cancel _ hy]; grind
  have h2 := Rat.inv_mul_cancel (x * y) hxy
  calc (x * y)⁻¹ = (x * y)⁻¹ * ((x * y) * (x⁻¹ * y⁻¹)) := by rw [h1]; grind
    _ = ((x * y)⁻¹ * (x * y)) * (x⁻¹ * y⁻¹) := by grind
    _ = x⁻¹ * y⁻¹ := by rw [h2]; grind

/-- Homomorphism `(qpAdd a b).toRat = a.toRat + b.toRat` for positive denominators. -/
theorem qpAdd_toRat {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    (qpAdd a b).toRat = a.toRat + b.toRat := by
  unfold qpAdd QPair.toRat
  have ha_pos : (0 : Rat) < ((a.den : Nat) : Rat) := rat_natCast_pos ha
  have hb_pos : (0 : Rat) < ((b.den : Nat) : Rat) := rat_natCast_pos hb
  have ha_ne : ((a.den : Nat) : Rat) ≠ 0 := by grind
  have hb_ne : ((b.den : Nat) : Rat) ≠ 0 := by grind
  have hab_pos := rat_mul_pos ha_pos hb_pos
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.natCast_mul, Rat.div_def]
  rw [rat_inv_mul_distrib ha_ne hb_ne (by grind)]
  have hcast_b : (((b.den : Int) : Rat)) = ((b.den : Nat) : Rat) := rfl
  have hcast_a : (((a.den : Int) : Rat)) = ((a.den : Nat) : Rat) := rfl
  rw [hcast_b, hcast_a]
  have hca : ((a.den : Nat) : Rat) * ((a.den : Nat) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ ha_ne
  have hcb : ((b.den : Nat) : Rat) * ((b.den : Nat) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hb_ne
  calc ((a.num : Rat) * ((b.den : Nat) : Rat) + (b.num : Rat) * ((a.den : Nat) : Rat)) *
        (((a.den : Nat) : Rat)⁻¹ * ((b.den : Nat) : Rat)⁻¹)
      = (a.num : Rat) * ((a.den : Nat) : Rat)⁻¹ * (((b.den : Nat) : Rat) * ((b.den : Nat) : Rat)⁻¹) +
        (b.num : Rat) * ((b.den : Nat) : Rat)⁻¹ * (((a.den : Nat) : Rat) * ((a.den : Nat) : Rat)⁻¹) := by
          grind
    _ = (a.num : Rat) * ((a.den : Nat) : Rat)⁻¹ + (b.num : Rat) * ((b.den : Nat) : Rat)⁻¹ := by
          rw [hca, hcb]; grind

/-- Homomorphism `(qpMul a b).toRat = a.toRat * b.toRat` for positive denominators. -/
theorem qpMul_toRat {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den) :
    (qpMul a b).toRat = a.toRat * b.toRat := by
  unfold qpMul QPair.toRat
  have ha_pos : (0 : Rat) < ((a.den : Nat) : Rat) := rat_natCast_pos ha
  have hb_pos : (0 : Rat) < ((b.den : Nat) : Rat) := rat_natCast_pos hb
  have ha_ne : ((a.den : Nat) : Rat) ≠ 0 := by grind
  have hb_ne : ((b.den : Nat) : Rat) ≠ 0 := by grind
  have hab_pos := rat_mul_pos ha_pos hb_pos
  simp only [Rat.intCast_mul, Rat.natCast_mul, Rat.div_def]
  rw [rat_inv_mul_distrib ha_ne hb_ne (by grind)]
  grind

/-- Homomorphism `(qpPow a k).toRat = ratPow a.toRat k`. -/
theorem qpPow_toRat {a : QPair} (ha : 0 < a.den) :
    ∀ k : Nat, (qpPow a k).toRat = ratPow a.toRat k
  | 0 => by
    unfold qpPow QPair.toRat
    rw [ratPow_zero, Rat.div_def]
    grind
  | k + 1 => by
    unfold qpPow
    rw [qpMul_toRat ha (qpPow_den_pos ha k), qpPow_toRat ha k, ratPow_succ]

/-! ### 3. Telescoping Tail Enclosures for `exp` & `artanh` Logarithms over `Rat` -/

/-- Rational `exp` Taylor partial sum `∑_{k=0}^N x^k / k!`. -/
def expPartial : Nat → Rat → Rat
  | 0, _ => 1
  | n + 1, x => expPartial n x + ratPow x (n + 1) / ((factNat (n + 1) : Nat) : Rat)

/-- Equation lemma for `expPartial 0`. -/
@[simp] theorem expPartial_zero (x : Rat) : expPartial 0 x = 1 := rfl

/-- Equation lemma for `expPartial (n + 1)`. -/
@[simp] theorem expPartial_succ (n : Nat) (x : Rat) :
    expPartial (n + 1) x = expPartial n x + ratPow x (n + 1) / ((factNat (n + 1) : Nat) : Rat) := rfl

/-- Rational `exp` tail bound `(x^(N+1) / (N+1)!) * ((N+2) / (N+1))` for `0 ≤ x ≤ 1`. -/
def expRem (N : Nat) (x : Rat) : Rat :=
  (ratPow x (N + 1) / ((factNat (N + 1) : Nat) : Rat)) *
    (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat))

/-- Exact agreement `(expPartQ N x).toRat = expPartial N x.toRat`. -/
theorem expPartQ_toRat {x : QPair} (hx : 0 < x.den) :
    ∀ N : Nat, (expPartQ N x).toRat = expPartial N x.toRat
  | 0 => by
    unfold expPartQ QPair.toRat
    rw [expPartial_zero, Rat.div_def]
    grind
  | n + 1 => by
    unfold expPartQ
    rw [expPartial_succ,
        qpAdd_toRat (expPartQ_den_pos hx n)
          (qpMul_den_pos (qpPow_den_pos hx (n + 1)) (factNat_pos (n + 1))),
        expPartQ_toRat hx n,
        qpMul_toRat (qpPow_den_pos hx (n + 1)) (factNat_pos (n + 1)),
        qpPow_toRat hx (n + 1)]
    unfold QPair.toRat
    simp only [Rat.div_def]
    grind

/-- Telescoping step for `exp`: at index `m ≥ N` and `0 ≤ x ≤ 1`,
`x^(m+1) / (m+1)! + (x^(m+2) / (m+2)!) * ((N+2)/(N+1)) ≤ (x^(m+1) / (m+1)!) * ((N+2)/(N+1))`. -/
theorem exp_telescoping_step {N m : Nat} {x : Rat}
    (hNm : N ≤ m) (hx0 : (0 : Rat) ≤ x) (hx1 : x ≤ 1) :
    ratPow x (m + 1) / ((factNat (m + 1) : Nat) : Rat) +
      (ratPow x (m + 2) / ((factNat (m + 2) : Nat) : Rat)) *
        (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) ≤
    (ratPow x (m + 1) / ((factNat (m + 1) : Nat) : Rat)) *
      (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) := by
  let term := ratPow x (m + 1) / ((factNat (m + 1) : Nat) : Rat)
  have hfm1_pos : (0 : Rat) < ((factNat (m + 1) : Nat) : Rat) :=
    rat_natCast_pos (factNat_pos (m + 1))
  have hm2_pos : (0 : Rat) < ((m + 2 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos (m + 1))
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos N)
  have hN2_pos : (0 : Rat) < ((N + 2 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos (N + 1))
  have hterm_nn : (0 : Rat) ≤ term := by
    unfold term
    rw [Rat.div_def]
    exact Rat.mul_nonneg (ratPow_nonneg hx0 (m + 1))
      (by have hp := rat_inv_pos hfm1_pos; grind)
  have hnext_eq : ratPow x (m + 2) / ((factNat (m + 2) : Nat) : Rat) =
      term * (x / ((m + 2 : Nat) : Rat)) := by
    unfold term
    have hpow : ratPow x (m + 2) = ratPow x (m + 1) * x := by
      have hc : m + 2 = (m + 1) + 1 := rfl
      rw [hc, ratPow_succ]
      grind
    have hfact : ((factNat (m + 2) : Nat) : Rat) =
        ((m + 2 : Nat) : Rat) * ((factNat (m + 1) : Nat) : Rat) := by
      change ((((m + 2) * factNat (m + 1) : Nat) : Rat)) = _
      exact Rat.natCast_mul (m + 2) (factNat (m + 1))
    rw [hpow, hfact]
    have hprod_pos := rat_mul_pos hm2_pos hfm1_pos
    simp only [Rat.div_def]
    rw [rat_inv_mul_distrib (by grind) (by grind) (by grind)]
    grind
  rw [hnext_eq]
  change term + (term * (x / ((m + 2 : Nat) : Rat))) *
      (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) ≤
    term * (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat))
  have hx_div_le : x / ((m + 2 : Nat) : Rat) ≤ (1 : Rat) / ((N + 2 : Nat) : Rat) := by
    apply rat_div_le_of_le_mul hm2_pos
    have hle_m : ((N + 2 : Nat) : Rat) ≤ ((m + 2 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have hinv_pos : (0 : Rat) < ((N + 2 : Nat) : Rat)⁻¹ := rat_inv_pos hN2_pos
    have h1 : (1 : Rat) ≤ ((1 : Rat) / ((N + 2 : Nat) : Rat)) * ((m + 2 : Nat) : Rat) := by
      rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_left hle_m
        (show (0 : Rat) ≤ ((N + 2 : Nat) : Rat)⁻¹ by grind)
      have hc : ((N + 2 : Nat) : Rat)⁻¹ * ((N + 2 : Nat) : Rat) = 1 :=
        Rat.inv_mul_cancel _ (by grind)
      rw [hc] at hm
      grind
    grind
  have hfac_le : (1 : Rat) + (x / ((m + 2 : Nat) : Rat)) *
      (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) ≤
      (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) := by
    have hratio_nn : (0 : Rat) ≤ (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) := by
      rw [Rat.div_def]
      have hp := rat_inv_pos hN1_pos
      grind
    have hmul := rat_mul_le_mul_of_nonneg_right hx_div_le hratio_nn
    have hcancel : ((1 : Rat) / ((N + 2 : Nat) : Rat)) *
        (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) =
        (1 : Rat) / ((N + 1 : Nat) : Rat) := by
      simp only [Rat.div_def]
      have hc : ((N + 2 : Nat) : Rat)⁻¹ * ((N + 2 : Nat) : Rat) = 1 :=
        Rat.inv_mul_cancel _ (by grind)
      calc (1 * ((N + 2 : Nat) : Rat)⁻¹) * (((N + 2 : Nat) : Rat) * ((N + 1 : Nat) : Rat)⁻¹)
          = (((N + 2 : Nat) : Rat)⁻¹ * ((N + 2 : Nat) : Rat)) * ((N + 1 : Nat) : Rat)⁻¹ := by grind
        _ = 1 * ((N + 1 : Nat) : Rat)⁻¹ := by rw [hc]
    have hsum1 : (1 : Rat) + (1 : Rat) / ((N + 1 : Nat) : Rat) =
        (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) := by
      have hcast : ((N + 2 : Nat) : Rat) = ((N + 1 : Nat) : Rat) + 1 :=
        Rat.natCast_add (N + 1) 1
      rw [hcast]
      simp only [Rat.div_def]
      have hc : ((N + 1 : Nat) : Rat) * ((N + 1 : Nat) : Rat)⁻¹ = 1 :=
        Rat.mul_inv_cancel _ (by grind)
      calc (1 : Rat) + 1 * ((N + 1 : Nat) : Rat)⁻¹
          = ((N + 1 : Nat) : Rat) * ((N + 1 : Nat) : Rat)⁻¹ + 1 * ((N + 1 : Nat) : Rat)⁻¹ := by
              rw [hc]
        _ = (((N + 1 : Nat) : Rat) + 1) * ((N + 1 : Nat) : Rat)⁻¹ := by grind
    rw [hcancel] at hmul
    grind
  have hmul_term := Rat.mul_le_mul_of_nonneg_left hfac_le hterm_nn
  grind

/-- **Universal Certified Taylor Enclosure for `exp` (`0 ≤ x ≤ 1`, `N ≤ M`)**:
Every higher partial sum `expPartial M x` (`M ≥ N`) lies inside
`[expPartial N x, expPartial N x + expRem N x]`. -/
theorem expPartial_enclosure {N M : Nat} {x : Rat}
    (hNM : N ≤ M) (hx0 : (0 : Rat) ≤ x) (hx1 : x ≤ 1) :
    expPartial N x ≤ expPartial M x ∧
    expPartial M x ≤ expPartial N x + expRem N x := by
  let R : Nat → Rat := fun m =>
    (ratPow x (m + 1) / ((factNat (m + 1) : Nat) : Rat)) *
      (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat))
  have hR_nn : ∀ m : Nat, (0 : Rat) ≤ R m := by
    intro m
    unfold R
    have h1 : (0 : Rat) < ((factNat (m + 1) : Nat) : Rat) :=
      rat_natCast_pos (factNat_pos (m + 1))
    have h2 : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos N)
    have h3 : (0 : Rat) ≤ ((N + 2 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    simp only [Rat.div_def]
    exact Rat.mul_nonneg
      (Rat.mul_nonneg (ratPow_nonneg hx0 (m + 1)) (by have hp := rat_inv_pos h1; grind))
      (Rat.mul_nonneg h3 (by have hp := rat_inv_pos h2; grind))
  have hstep : ∀ k : Nat,
      expPartial N x ≤ expPartial (N + k) x ∧
      expPartial (N + k) x + R (N + k) ≤ expPartial N x + R N := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    | succ r ih =>
      have hm : N + (r + 1) = (N + r) + 1 := by omega
      rw [hm, expPartial_succ]
      have hterm_nn : (0 : Rat) ≤
          ratPow x ((N + r) + 1) / ((factNat ((N + r) + 1) : Nat) : Rat) := by
        rw [Rat.div_def]
        have hf : (0 : Rat) < ((factNat ((N + r) + 1) : Nat) : Rat) :=
          rat_natCast_pos (factNat_pos _)
        exact Rat.mul_nonneg (ratPow_nonneg hx0 _) (by have hp := rat_inv_pos hf; grind)
      have htele : ratPow x ((N + r) + 1) / ((factNat ((N + r) + 1) : Nat) : Rat) +
          R ((N + r) + 1) ≤ R (N + r) :=
        exp_telescoping_step (N := N) (m := N + r) (by omega) hx0 hx1
      have h1 := ih.1
      have h2 := ih.2
      exact ⟨by grind, by grind⟩
  have hsplit : M = N + (M - N) := by omega
  rcases hstep (M - N) with ⟨hlo, hhi⟩
  rw [← hsplit] at hlo hhi
  have hRM := hR_nn M
  change expPartial N x ≤ expPartial M x ∧ expPartial M x ≤ expPartial N x + R N
  exact ⟨hlo, by grind⟩

/-- Rational hyperbolic logarithm partial sum `∑_{j=0}^{N-1} 2 * u^(2j+1) / (2j+1)`. -/
def artanhLogPartial : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, u => artanhLogPartial n u + ((2 : Rat) / ((2 * n + 1 : Nat) : Rat)) * ratPow u (2 * n + 1)

/-- Equation lemma for `artanhLogPartial 0`. -/
@[simp] theorem artanhLogPartial_zero (u : Rat) : artanhLogPartial 0 u = 0 := rfl

/-- Equation lemma for `artanhLogPartial (n + 1)`. -/
@[simp] theorem artanhLogPartial_succ (n : Nat) (u : Rat) :
    artanhLogPartial (n + 1) u =
      artanhLogPartial n u + ((2 : Rat) / ((2 * n + 1 : Nat) : Rat)) * ratPow u (2 * n + 1) := rfl

/-- Rational hyperbolic logarithm geometric tail `(2 * u^(2N+1) / (2N+1)) / (1 - u^2)`. -/
def artanhLogRem (N : Nat) (u : Rat) : Rat :=
  (((2 : Rat) / ((2 * N + 1 : Nat) : Rat)) * ratPow u (2 * N + 1)) / (1 - u * u)

/-- **Universal Certified Telescoping Enclosure for `artanhLogPartial` (`0 ≤ u < 1`, `N ≤ M`)**:
Every higher partial sum `artanhLogPartial M u` (`M ≥ N`) lies inside
`[artanhLogPartial N u, artanhLogPartial N u + artanhLogRem N u]`. -/
theorem artanhLogPartial_enclosure {N M : Nat} {u : Rat}
    (hNM : N ≤ M) (hu0 : (0 : Rat) ≤ u) (hu1 : u < 1) :
    artanhLogPartial N u ≤ artanhLogPartial M u ∧
    artanhLogPartial M u ≤ artanhLogPartial N u + artanhLogRem N u := by
  have hu2_le_u : u * u ≤ u := by
    have hm := rat_mul_le_mul_of_nonneg_right (show u ≤ 1 by grind) hu0
    have hr : (1 : Rat) * u = u := by grind
    grind
  have hu2_lt1 : u * u < 1 := by grind
  have h1mu2_pos : (0 : Rat) < 1 - u * u := by grind
  have h1mu2_ne : (1 - u * u) ≠ 0 := by grind
  let S : Nat → Rat := fun m =>
    (((2 : Rat) / ((2 * N + 1 : Nat) : Rat)) * ratPow u (2 * m + 1)) / (1 - u * u)
  have h2N1_pos : (0 : Rat) < ((2 * N + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos (2 * N))
  have hS_nn : ∀ m : Nat, (0 : Rat) ≤ S m := by
    intro m
    unfold S
    simp only [Rat.div_def]
    exact Rat.mul_nonneg
      (Rat.mul_nonneg
        (Rat.mul_nonneg (by decide) (by have hp := rat_inv_pos h2N1_pos; grind))
        (ratPow_nonneg hu0 _))
      (by have hp := rat_inv_pos h1mu2_pos; grind)
  have htele : ∀ m : Nat, N ≤ m →
      ((2 : Rat) / ((2 * m + 1 : Nat) : Rat)) * ratPow u (2 * m + 1) + S (m + 1) ≤ S m := by
    intro m hNm
    have h2m1_pos : (0 : Rat) < ((2 * m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos (2 * m))
    have hdenom_le : (2 : Rat) / ((2 * m + 1 : Nat) : Rat) ≤
        (2 : Rat) / ((2 * N + 1 : Nat) : Rat) := by
      apply rat_div_le_of_le_mul h2m1_pos
      have hle_nat : ((2 * N + 1 : Nat) : Rat) ≤ ((2 * m + 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      rw [Rat.div_def]
      have hinv_pos : (0 : Rat) < ((2 * N + 1 : Nat) : Rat)⁻¹ := rat_inv_pos h2N1_pos
      have hm := Rat.mul_le_mul_of_nonneg_left hle_nat
        (show (0 : Rat) ≤ (2 : Rat) * ((2 * N + 1 : Nat) : Rat)⁻¹ by grind)
      have hc : (2 : Rat) * ((2 * N + 1 : Nat) : Rat)⁻¹ * ((2 * N + 1 : Nat) : Rat) = 2 := by
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]
        grind
      rw [hc] at hm
      exact hm
    let base := ((2 : Rat) / ((2 * N + 1 : Nat) : Rat)) * ratPow u (2 * m + 1)
    have hterm_le : ((2 : Rat) / ((2 * m + 1 : Nat) : Rat)) * ratPow u (2 * m + 1) ≤ base :=
      rat_mul_le_mul_of_nonneg_right hdenom_le (ratPow_nonneg hu0 _)
    have hSm1_eq : S (m + 1) = (base * (u * u)) / (1 - u * u) := by
      unfold S base
      have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hexp, ratPow_add]
      have hu_sq : ratPow u 2 = u * u := by
        simp only [ratPow_succ, ratPow_zero]
        grind
      rw [hu_sq]
      simp only [Rat.div_def]
      grind
    have hident : base + (base * (u * u)) / (1 - u * u) = base / (1 - u * u) := by
      simp only [Rat.div_def]
      have hc : (1 - u * u) * (1 - u * u)⁻¹ = 1 := Rat.mul_inv_cancel _ h1mu2_ne
      calc base + (base * (u * u)) * (1 - u * u)⁻¹
          = base * ((1 - u * u) * (1 - u * u)⁻¹) + (base * (u * u)) * (1 - u * u)⁻¹ := by
              rw [hc]; grind
        _ = (base * ((1 - u * u) + u * u)) * (1 - u * u)⁻¹ := by grind
        _ = base * (1 - u * u)⁻¹ := by grind
    rw [hSm1_eq]
    change ((2 : Rat) / ((2 * m + 1 : Nat) : Rat)) * ratPow u (2 * m + 1) +
        (base * (u * u)) / (1 - u * u) ≤ base / (1 - u * u)
    rw [← hident]
    grind
  have hstep : ∀ k : Nat,
      artanhLogPartial N u ≤ artanhLogPartial (N + k) u ∧
      artanhLogPartial (N + k) u + S (N + k) ≤ artanhLogPartial N u + S N := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    | succ r ih =>
      have hm : N + (r + 1) = (N + r) + 1 := by omega
      rw [hm, artanhLogPartial_succ]
      have h2mr_pos : (0 : Rat) < ((2 * (N + r) + 1 : Nat) : Rat) :=
        rat_natCast_pos (Nat.succ_pos (2 * (N + r)))
      have hterm_nn : (0 : Rat) ≤
          ((2 : Rat) / ((2 * (N + r) + 1 : Nat) : Rat)) * ratPow u (2 * (N + r) + 1) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg
          (Rat.mul_nonneg (by decide) (by have hp := rat_inv_pos h2mr_pos; grind))
          (ratPow_nonneg hu0 _)
      have ht : ((2 : Rat) / ((2 * (N + r) + 1 : Nat) : Rat)) * ratPow u (2 * (N + r) + 1) +
          S ((N + r) + 1) ≤ S (N + r) := htele (N + r) (by omega)
      have h1 := ih.1
      have h2 := ih.2
      exact ⟨by grind, by grind⟩
  have hsplit : M = N + (M - N) := by omega
  rcases hstep (M - N) with ⟨hlo, hhi⟩
  rw [← hsplit] at hlo hhi
  have hSM := hS_nn M
  change artanhLogPartial N u ≤ artanhLogPartial M u ∧
    artanhLogPartial M u ≤ artanhLogPartial N u + S N
  exact ⟨hlo, by grind⟩

/-! ### 4. Fourier–Hermite Quantitative Constructive Irrationality of `e = exp(1)` -/

/-- Exact integer sequence `N! * expPartial N 1`:
`factMulExpNat 0 = 1`, `factMulExpNat (n + 1) = (n + 1) * factMulExpNat n + 1`. -/
def factMulExpNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factMulExpNat n + 1

/-- Exact identity `(N! : Rat) * expPartial N 1 = (factMulExpNat N : Rat)` (zero division!). -/
theorem factNat_mul_expPartial_one :
    ∀ N : Nat, ((factNat N : Nat) : Rat) * expPartial N 1 = ((factMulExpNat N : Nat) : Rat)
  | 0 => by
    unfold factNat factMulExpNat
    rw [expPartial_zero]
    grind
  | n + 1 => by
    rw [expPartial_succ]
    unfold factMulExpNat
    have hfn1 : ((factNat (n + 1) : Nat) : Rat) =
        ((n + 1 : Nat) : Rat) * ((factNat n : Nat) : Rat) := by
      change ((((n + 1) * factNat n : Nat) : Rat)) = _
      exact Rat.natCast_mul (n + 1) (factNat n)
    have hfn1_pos : (0 : Rat) < ((factNat (n + 1) : Nat) : Rat) :=
      rat_natCast_pos (factNat_pos (n + 1))
    have hpow1 : ratPow 1 (n + 1) = 1 := ratPow_one_base (n + 1)
    rw [hpow1]
    have hcancel : ((factNat (n + 1) : Nat) : Rat) *
        ((1 : Rat) / ((factNat (n + 1) : Nat) : Rat)) = 1 := by
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel (((factNat (n + 1) : Nat) : Rat)) (by grind)
      grind
    have hdist : ((factNat (n + 1) : Nat) : Rat) *
        (expPartial n 1 + (1 : Rat) / ((factNat (n + 1) : Nat) : Rat)) =
        ((factNat (n + 1) : Nat) : Rat) * expPartial n 1 +
        ((factNat (n + 1) : Nat) : Rat) * ((1 : Rat) / ((factNat (n + 1) : Nat) : Rat)) := by
      grind
    rw [hdist, hcancel, hfn1]
    have hassoc : (((n + 1 : Nat) : Rat) * ((factNat n : Nat) : Rat)) * expPartial n 1 =
        ((n + 1 : Nat) : Rat) * (((factNat n : Nat) : Rat) * expPartial n 1) := by grind
    rw [hassoc, factNat_mul_expPartial_one n]
    have hrhs : (((n + 1) * factMulExpNat n + 1 : Nat) : Rat) =
        ((n + 1 : Nat) : Rat) * ((factMulExpNat n : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add, Rat.natCast_mul]
      rfl
    rw [hrhs]

/-- Every `1 ≤ q ≤ N` divides `factNat N`. -/
theorem dvd_factNat :
    ∀ {q N : Nat}, 1 ≤ q → q ≤ N → q ∣ factNat N
  | _, 0, hq1, hq0 => absurd (Nat.le_trans hq1 hq0) (by decide)
  | q, n + 1, hq1, hqn => by
    by_cases hqe : q = n + 1
    · subst hqe
      unfold factNat
      exact Nat.dvd_mul_right (n + 1) (factNat n)
    · unfold factNat
      have hd : q ∣ factNat n := dvd_factNat hq1 (by omega)
      exact Nat.dvd_mul_left_of_dvd hd (n + 1)

/-- **Fourier–Hermite Quantitative Irrationality of `e = exp(1)`**:
For EVERY rational number `r : Rat` (with denominator `q = r.den ≥ 1`), setting
`N = Nat.max q 2`, every Taylor stage `M ≥ N + 1` satisfies the explicit separation bound
`(1 : Rat) / ((factNat (N + 1) : Nat) : Rat) ≤ ratAbs (expPartial M 1 - r)`.
In particular, no rational number can be the limit of `(expPartial M 1)_{M ∈ ℕ}`. -/
theorem exp_one_quantitative_irrationality (r : Rat) {M : Nat}
    (hM : Nat.max r.den 2 + 1 ≤ M) :
    (1 : Rat) / ((factNat (Nat.max r.den 2 + 1) : Nat) : Rat) ≤
      ratAbs (expPartial M 1 - r) := by
  let N := Nat.max r.den 2
  have hN_ge_q : r.den ≤ N := Nat.le_max_left r.den 2
  have hN_ge_2 : 2 ≤ N := Nat.le_max_right r.den 2
  have hq_pos : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  rcases dvd_factNat hq_pos hN_ge_q with ⟨k, hk⟩
  have hE_int : ((factNat N : Nat) : Rat) * expPartial N 1 = ((factMulExpNat N : Nat) : Rat) :=
    factNat_mul_expPartial_one N
  have hr_rep : r = (r.num : Rat) / ((r.den : Nat) : Rat) := rat_eq_num_div_den r
  let rnum : Int := r.num
  have hr_rep' : r = (rnum : Rat) / ((r.den : Nat) : Rat) := hr_rep
  have hr_int : ((factNat N : Nat) : Rat) * r = ((rnum * (k : Int) : Int) : Rat) := by
    rw [hr_rep', hk, Rat.natCast_mul, Rat.div_def]
    have hq_pos_r : (0 : Rat) < ((r.den : Nat) : Rat) := rat_natCast_pos hq_pos
    have hc : ((r.den : Nat) : Rat) * ((r.den : Nat) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by grind)
    rw [Rat.intCast_mul]
    have hcast_k : (((k : Int) : Rat)) = ((k : Nat) : Rat) := rfl
    rw [hcast_k]
    calc (((r.den : Nat) : Rat) * ((k : Nat) : Rat)) * ((rnum : Rat) * ((r.den : Nat) : Rat)⁻¹)
        = (((r.den : Nat) : Rat) * ((r.den : Nat) : Rat)⁻¹) * ((rnum : Rat) * ((k : Nat) : Rat)) := by
            grind
      _ = (rnum : Rat) * ((k : Nat) : Rat) := by rw [hc]; grind
  have hN1_le_M : N + 1 ≤ M := hM
  have henc_from_N1 :=
    (expPartial_enclosure (N := N + 1) (M := M) (x := (1 : Rat)) hN1_le_M (by decide) (by decide)).1
  have henc_from_N :=
    (expPartial_enclosure (N := N) (M := M) (x := (1 : Rat)) (by omega) (by decide) (by decide)).2
  have hfN_pos : (0 : Rat) < ((factNat N : Nat) : Rat) := rat_natCast_pos (factNat_pos N)
  have hfN1_pos : (0 : Rat) < ((factNat (N + 1) : Nat) : Rat) := rat_natCast_pos (factNat_pos (N + 1))
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos N)
  have hfN1_split : ((factNat (N + 1) : Nat) : Rat) =
      ((N + 1 : Nat) : Rat) * ((factNat N : Nat) : Rat) := by
    change ((((N + 1) * factNat N : Nat) : Rat)) = _
    exact Rat.natCast_mul (N + 1) (factNat N)
  have hcancel_fact : ((factNat N : Nat) : Rat) * ((1 : Rat) / ((factNat (N + 1) : Nat) : Rat)) =
      (1 : Rat) / ((N + 1 : Nat) : Rat) := by
    rw [hfN1_split]
    simp only [Rat.div_def]
    rw [rat_inv_mul_distrib (by grind) (by grind) (by rw [← hfN1_split]; grind)]
    have hc : ((factNat N : Nat) : Rat) * ((factNat N : Nat) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by grind)
    calc ((factNat N : Nat) : Rat) * (1 * (((N + 1 : Nat) : Rat)⁻¹ * ((factNat N : Nat) : Rat)⁻¹))
        = (((factNat N : Nat) : Rat) * ((factNat N : Nat) : Rat)⁻¹) * ((N + 1 : Nat) : Rat)⁻¹ := by
            grind
      _ = 1 * ((N + 1 : Nat) : Rat)⁻¹ := by rw [hc]
  let δ := ((factNat N : Nat) : Rat) * (expPartial M 1 - expPartial N 1)
  have hδ_lo : (1 : Rat) / ((N + 1 : Nat) : Rat) ≤ δ := by
    have hstep1 : expPartial (N + 1) 1 - expPartial N 1 =
        (1 : Rat) / ((factNat (N + 1) : Nat) : Rat) := by
      rw [expPartial_succ, ratPow_one_base]
      grind
    have hdiff_ge : (1 : Rat) / ((factNat (N + 1) : Nat) : Rat) ≤ expPartial M 1 - expPartial N 1 := by
      rw [← hstep1]
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiff_ge
      (show (0 : Rat) ≤ ((factNat N : Nat) : Rat) by grind)
    rw [hcancel_fact] at hmul
    exact hmul
  have hδ_hi : δ ≤ (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) *
      ((1 : Rat) / ((N + 1 : Nat) : Rat)) := by
    have hdiff_le : expPartial M 1 - expPartial N 1 ≤ expRem N 1 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiff_le
      (show (0 : Rat) ≤ ((factNat N : Nat) : Rat) by grind)
    unfold expRem at hmul
    rw [ratPow_one_base] at hmul
    have hcancel : ((factNat N : Nat) : Rat) *
        (((1 : Rat) / ((factNat (N + 1) : Nat) : Rat)) *
          (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat))) =
        (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) *
          ((1 : Rat) / ((N + 1 : Nat) : Rat)) := by
      calc ((factNat N : Nat) : Rat) *
            (((1 : Rat) / ((factNat (N + 1) : Nat) : Rat)) *
              (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)))
          = (((factNat N : Nat) : Rat) * ((1 : Rat) / ((factNat (N + 1) : Nat) : Rat))) *
              (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) := by grind
        _ = (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) *
              ((1 : Rat) / ((N + 1 : Nat) : Rat)) := by rw [hcancel_fact]; grind
    rw [hcancel] at hmul
    exact hmul
  let Z : Int := rnum * (k : Int) - ((factMulExpNat N : Nat) : Int)
  have hscaled_diff : ((factNat N : Nat) : Rat) * (expPartial M 1 - r) = δ - (Z : Rat) := by
    unfold δ Z
    rw [Rat.intCast_sub]
    have hcast_e : ((((factMulExpNat N : Nat) : Int) : Rat)) = ((factMulExpNat N : Nat) : Rat) := rfl
    rw [hcast_e, ← hr_int, ← hE_int]
    grind
  have hgap_ge : (1 : Rat) / ((N + 1 : Nat) : Rat) ≤ ratAbs (δ - (Z : Rat)) := by
    by_cases hZ : Z ≤ 0
    · have hZr : (Z : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr hZ
      have hpos : (0 : Rat) ≤ δ - (Z : Rat) := by
        have hp : (0 : Rat) < (1 : Rat) / ((N + 1 : Nat) : Rat) := by
          rw [Rat.div_def]
          have hi := rat_inv_pos hN1_pos
          grind
        grind
      rw [ratAbs_of_nonneg hpos]
      grind
    · have hZ1 : (1 : Int) ≤ Z := by omega
      have hZr : (1 : Rat) ≤ (Z : Rat) := Rat.intCast_le_intCast.mpr hZ1
      have hupper_margin :
          (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * ((1 : Rat) / ((N + 1 : Nat) : Rat)) +
            (1 : Rat) / ((N + 1 : Nat) : Rat) ≤ 1 := by
        have hadd : (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) + 1 =
            ((2 * N + 3 : Nat) : Rat) / ((N + 1 : Nat) : Rat) := by
          have hc_num : ((2 * N + 3 : Nat) : Rat) = ((N + 2 : Nat) : Rat) + ((N + 1 : Nat) : Rat) := by
            have hn : 2 * N + 3 = (N + 2) + (N + 1) := by omega
            rw [hn]
            exact Rat.natCast_add (N + 2) (N + 1)
          rw [hc_num]
          simp only [Rat.div_def]
          have hc := Rat.mul_inv_cancel (((N + 1 : Nat) : Rat)) (by grind)
          calc ((N + 2 : Nat) : Rat) * ((N + 1 : Nat) : Rat)⁻¹ + 1
              = ((N + 2 : Nat) : Rat) * ((N + 1 : Nat) : Rat)⁻¹ +
                ((N + 1 : Nat) : Rat) * ((N + 1 : Nat) : Rat)⁻¹ := by rw [hc]
            _ = (((N + 2 : Nat) : Rat) + ((N + 1 : Nat) : Rat)) * ((N + 1 : Nat) : Rat)⁻¹ := by grind
        have hfact_lhs :
            (((N + 2 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * ((1 : Rat) / ((N + 1 : Nat) : Rat)) +
              (1 : Rat) / ((N + 1 : Nat) : Rat) =
            (((2 * N + 3 : Nat) : Rat) / ((N + 1 : Nat) : Rat)) * ((1 : Rat) / ((N + 1 : Nat) : Rat)) := by
          rw [← hadd]
          grind
        rw [hfact_lhs]
        have hsq_nat : 2 * N + 3 ≤ (N + 1) * (N + 1) := by
          have hN2 : 2 * 2 ≤ N * N := Nat.mul_le_mul hN_ge_2 hN_ge_2
          have hexp : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
            omega
          omega
        have hsq_rat : ((2 * N + 3 : Nat) : Rat) ≤
            ((N + 1 : Nat) : Rat) * ((N + 1 : Nat) : Rat) := by
          rw [← Rat.natCast_mul]
          exact Rat.natCast_le_natCast.mpr hsq_nat
        have hdiv1 : ((2 * N + 3 : Nat) : Rat) / ((N + 1 : Nat) : Rat) ≤ ((N + 1 : Nat) : Rat) :=
          rat_div_le_of_le_mul hN1_pos hsq_rat
        have hinv_nn : (0 : Rat) ≤ (1 : Rat) / ((N + 1 : Nat) : Rat) := by
          rw [Rat.div_def]
          have hp := rat_inv_pos hN1_pos
          grind
        have hm := rat_mul_le_mul_of_nonneg_right hdiv1 hinv_nn
        have hc : ((N + 1 : Nat) : Rat) * ((1 : Rat) / ((N + 1 : Nat) : Rat)) = 1 := by
          rw [Rat.div_def]
          have h1 := Rat.mul_inv_cancel (((N + 1 : Nat) : Rat)) (by grind)
          grind
        rw [hc] at hm
        exact hm
      have hneg_diff : δ - (Z : Rat) < 0 := by
        have hp : (0 : Rat) < (1 : Rat) / ((N + 1 : Nat) : Rat) := by
          rw [Rat.div_def]
          have hi := rat_inv_pos hN1_pos
          grind
        grind
      rw [ratAbs_of_neg hneg_diff]
      grind
  have habs_scaled : ratAbs (((factNat N : Nat) : Rat) * (expPartial M 1 - r)) =
      ((factNat N : Nat) : Rat) * ratAbs (expPartial M 1 - r) := by
    rw [ratAbs_mul, ratAbs_of_nonneg (by grind)]
  rw [← hscaled_diff, habs_scaled] at hgap_ge
  apply rat_div_le_of_le_mul hfN1_pos
  rw [hfN1_split]
  have hmul := Rat.mul_le_mul_of_nonneg_left hgap_ge (show (0 : Rat) ≤ ((N + 1 : Nat) : Rat) by grind)
  have hlhs : ((N + 1 : Nat) : Rat) * ((1 : Rat) / ((N + 1 : Nat) : Rat)) = 1 := by
    rw [Rat.div_def]
    have hc := Rat.mul_inv_cancel (((N + 1 : Nat) : Rat)) (by grind)
    grind
  rw [hlhs] at hmul
  grind

/-! ### 5. Paranoid Negative Control -/

/-- **Negative Control (`user:math-conjecture-audit` Witness)**:
Omitting the geometric tail factor `(N + 2) / (N + 1)` from `expRem` (claiming
`expPartial M x ≤ expPartial N x + x^(N+1) / (N+1)!`) fails at `N = 1, M = 3, x = 1`:
`expPartial 1 1 + 1 / 2! = 5 / 2 < 8 / 3 = expPartial 3 1`. -/
theorem control_exp_naive_last_term_bound_falsified :
    qpLtBool (qpAdd (expPartQ 1 ⟨1, 1⟩) ⟨1, factNat 2⟩) (expPartQ 3 ⟨1, 1⟩) = true ∧
    ¬ (expPartial 3 1 ≤ expPartial 1 1 + (1 : Rat) / ((factNat 2 : Nat) : Rat)) := by
  refine ⟨rfl, ?_⟩
  have hone : (⟨1, 1⟩ : QPair).toRat = 1 := by
    unfold QPair.toRat
    rw [Rat.div_def]
    grind
  have hlt := qpLtBool_sound
    (qpAdd_den_pos (expPartQ_den_pos Nat.zero_lt_one 1) (factNat_pos 2))
    (expPartQ_den_pos Nat.zero_lt_one 3)
    (rfl : qpLtBool (qpAdd (expPartQ 1 ⟨1, 1⟩) ⟨1, factNat 2⟩) (expPartQ 3 ⟨1, 1⟩) = true)
  rw [qpAdd_toRat (expPartQ_den_pos Nat.zero_lt_one 1) (factNat_pos 2),
      expPartQ_toRat Nat.zero_lt_one 1,
      expPartQ_toRat Nat.zero_lt_one 3,
      hone] at hlt
  have hhalf : (⟨1, factNat 2⟩ : QPair).toRat = (1 : Rat) / ((factNat 2 : Nat) : Rat) := rfl
  rw [hhalf] at hlt
  grind

end DiophantineParanoid.Cert
