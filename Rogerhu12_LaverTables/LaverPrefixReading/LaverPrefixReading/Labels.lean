/-
  LaverPrefixReading/Labels.lean

  Zero-Mathlib (`Init`-only) formalization of Section 6 (`labels.tex` §§6.1–6.3,
  `lt-n-huge-en.tex` lines 927–1121):
    - §6.1 Stage-indexed canonical label pool `Pool R.M (s * s)` (descending time `t`,
      bottom cell `⊥` first, then ascending `A^c_5` stratum of positive cells),
      self-slots `v = t` without data self-reference, duplicate removal as canonical
      equality, the 3 enumeration filter tests, `LabelSlotSystem`, rank-0 bits `S_1, S_2`,
      rank-2 readings `R^+, R^-`, low & full qualification `H_X, G_X`, within-cell
      preorder `X ≼ Y`, and Lemma 6.1 (`back:order`)
    - §6.2 Auxiliary formula language (`R`, invariant rank-0 atoms, `¬`, `∧`,
      `∃` over labels/cells/numbers), dual signs `D^+_φ, D^-_φ` (6.2), monotonicity
      in free labels, and Lemma 6.2 (`sign:dual`) with explicit recursive bound `4m + 5`
    - §6.3 Guarded signs `B^+, B^-` (6.3), complementarity under low qualification
      without cell eligibility, conflict with `D^{-ε}` under eligibility, `(2g + 2)`-edge
      upward step along `u ≼ v`, and the 6-step alternating chain (6.4) in `N = 6(2g + 2)` edges
-/

import LaverPrefixReading.RowSystem

namespace LaverPrefixReading

/-! ### §6.1 Canonical Stage-Indexed Label Pool & Non-Circular Descending Enumeration -/

/-- Positive-cell record node storing data over already-constructed pool `Lower`
    (`labels.tex` lines 53–63). Self-slots (`v = time`) are interpreted as the
    candidate itself without entering a self-reference in `PosNode`. -/
structure PosNode (M : Type) (Lower : Type) : Type where
  time : Nat
  cell : RawCell
  s1 : Bool
  s2 : Bool
  curPos : Lower → Lower → Nat → Nat → Prop
  curNeg : Lower → Lower → Nat → Nat → Prop
  future : Nat → M → Lower

/-- Stage-indexed cumulative label pool:
    stage `0` holds bottom labels `β(n)` (`n : Nat`);
    stage `k + 1` adds positive-cell nodes whose lower-cell inputs and strict-future
    slot values live in `Pool M k`. -/
def Pool (M : Type) : Nat → Type
  | 0 => Nat
  | k + 1 => Pool M k ⊕ PosNode M (Pool M k)

@[inline] def inlPool {M : Type} {k : Nat} (y : Pool M k) : Pool M (k + 1) := Sum.inl y
@[inline] def inrPool {M : Type} {k : Nat} (node : PosNode M (Pool M k)) : Pool M (k + 1) := Sum.inr node

/-- Stage index `(s - 1 - t) * s + A.a5` for a positive cell `c = (p, A)` at time `t < s`.
    Strictly smaller for all `(v, c')` with `t < v < s`, and for all `(t, b)` with `b < c`. -/
def posStage (s t : Nat) (A : Marker6) : Nat :=
  (s - 1 - t) * s + A.a5

theorem posStage_lt_sq {s t p : Nat} {A : Marker6} {R : RowSystem s} {bd : BaseData R}
    (hc : CellValid bd t (.pos p A)) : posStage s t A < s * s := by
  dsimp [CellValid] at hc
  dsimp [posStage]
  have h1 : s - 1 - t + 1 ≤ s := by omega
  have h2 : (s - 1 - t) * s + A.a5 < (s - 1 - t) * s + s := by omega
  have h3 : (s - 1 - t) * s + s = (s - 1 - t + 1) * s := by
    rw [Nat.add_mul, Nat.one_mul]
  have h4 : (s - 1 - t + 1) * s ≤ s * s := Nat.mul_le_mul_right s h1
  omega

theorem posStage_lt_of_gt_time {s t v p pv : Nat} {A Av : Marker6}
    {R : RowSystem s} {bd : BaseData R}
    (hc : CellValid bd t (.pos p A)) (hcv : CellValid bd v (.pos pv Av))
    (htv : t < v) : posStage s v Av < posStage s t A := by
  dsimp [CellValid] at hc hcv
  dsimp [posStage]
  have h1 : s - 1 - v + 1 ≤ s - 1 - t := by omega
  have h2 : (s - 1 - v) * s + Av.a5 < (s - 1 - v) * s + s := by omega
  have h3 : (s - 1 - v) * s + s = (s - 1 - v + 1) * s := by
    rw [Nat.add_mul, Nat.one_mul]
  have h4 : (s - 1 - v + 1) * s ≤ (s - 1 - t) * s := Nat.mul_le_mul_right s h1
  omega

theorem posStage_lt_of_cellLt {s t pb pc : Nat} {Ab Ac : Marker6}
    {R : RowSystem s} {bd : BaseData R}
    (_hb : CellValid bd t (.pos pb Ab)) (hc : CellValid bd t (.pos pc Ac))
    (hlt : CellLt (.pos pb Ab) (.pos pc Ac)) :
    posStage s t Ab < posStage s t Ac := by
  dsimp [CellValid] at hc
  dsimp [CellLt] at hlt
  dsimp [posStage]
  omega

/-- Bottom label `β(n)` injected into `Pool M k`. -/
def betaPool {M : Type} : (k : Nat) → Nat → Pool M k
  | 0, n => n
  | k + 1, n => Sum.inl (betaPool k n)

/-- Embed `Pool M j` into `Pool M k` for `j ≤ k`. -/
def embedPool {M : Type} {j : Nat} : {k : Nat} → j ≤ k → Pool M j → Pool M k
  | 0, h, x =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero h
      hj ▸ x
  | k + 1, h, x =>
      if hjk : j ≤ k then
        inlPool (embedPool hjk x)
      else
        have hj : j = k + 1 := by omega
        hj ▸ x

theorem embedPool_step {M : Type} {j k : Nat} (h : j ≤ k + 1) (hjk : j ≤ k) (x : Pool M j) :
    embedPool h x = inlPool (embedPool hjk x) := by
  dsimp only [embedPool]
  split
  · rfl
  · omega

theorem embedPool_refl {M : Type} {j : Nat} (h : j ≤ j) (x : Pool M j) :
    embedPool h x = x := by
  cases j with
  | zero => rfl
  | succ k =>
    dsimp only [embedPool]
    split
    · omega
    · rfl

theorem embedPool_succ {M : Type} {j k : Nat} (h : j ≤ k) (x : Pool M j) :
    embedPool (Nat.le_succ_of_le h) x = inlPool (embedPool h x) :=
  embedPool_step (Nat.le_succ_of_le h) h x

theorem inlPool_eq_embedSucc {M : Type} {k : Nat} (x : Pool M k) :
    inlPool x = embedPool (Nat.le_succ k) x := by
  rw [embedPool_succ (Nat.le_refl k), embedPool_refl]

theorem embedPool_trans {M : Type} {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (x : Pool M i) :
    embedPool hjk (embedPool hij x) = embedPool (Nat.le_trans hij hjk) x := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    rfl
  | succ k ih =>
    by_cases hjk' : j ≤ k
    · have hik : i ≤ k := Nat.le_trans hij hjk'
      rw [embedPool_step hjk hjk', ih hij hjk', embedPool_step (Nat.le_trans hij hjk) hik]
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl hjk]

theorem embedPool_inj {M : Type} {j k : Nat} (h : j ≤ k) {x y : Pool M j}
    (heq : embedPool h x = embedPool h y) : x = y := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    exact heq
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk, embedPool_step h hjk] at heq
      injection heq with heq'
      exact ih hjk heq'
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h, embedPool_refl h] at heq
      exact heq

theorem embedPool_beta {M : Type} {j k : Nat} (h : j ≤ k) (n : Nat) :
    embedPool h (betaPool (M := M) j n) = betaPool (M := M) k n := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk, ih hjk]
      rfl
    · have hj : j = k + 1 := by omega
      subst hj
      exact embedPool_refl h (betaPool (k + 1) n)

/-- Project one stage down (`Sum.inl y ↦ y`, fallback `β(0)`). -/
def projOne {M : Type} {k : Nat} : Pool M (k + 1) → Pool M k
  | Sum.inl y => y
  | Sum.inr _ => betaPool k 0

/-- Project `Pool M k` down to `Pool M j` (`j ≤ k`); left-inverse to `embedPool`. -/
def projPool {M : Type} {j : Nat} : {k : Nat} → j ≤ k → Pool M k → Pool M j
  | 0, h, x =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero h
      hj ▸ x
  | k + 1, h, x =>
      if hjk : j ≤ k then
        projPool hjk (projOne x)
      else
        have hj : j = k + 1 := by omega
        hj ▸ x

theorem projPool_refl {M : Type} {j : Nat} (h : j ≤ j) (x : Pool M j) :
    projPool h x = x := by
  cases j with
  | zero => rfl
  | succ k =>
    dsimp only [projPool]
    split
    · omega
    · rfl

theorem projPool_embedPool {M : Type} {j k : Nat} (h : j ≤ k) (x : Pool M j) :
    projPool h (embedPool h x) = x := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]
      have hstep : projPool h (inlPool (embedPool hjk x)) = projPool hjk (embedPool hjk x) := by
        dsimp only [projPool]
        split
        · rfl
        · omega
      rw [hstep]
      exact ih hjk x
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h, projPool_refl h]

/-! ### Stage-Indexed Operations on `Pool M k` -/

def poolIsBeta {M : Type} : {k : Nat} → Pool M k → Bool
  | 0, _ => true
  | _ + 1, Sum.inl y => poolIsBeta y
  | _ + 1, Sum.inr _ => false

def poolBetaVal {M : Type} : {k : Nat} → Pool M k → Nat
  | 0, n => n
  | _ + 1, Sum.inl y => poolBetaVal y
  | _ + 1, Sum.inr _ => 0

def poolCell {M : Type} : {k : Nat} → Pool M k → RawCell
  | 0, _ => .bot
  | _ + 1, Sum.inl y => poolCell y
  | _ + 1, Sum.inr node => node.cell

def poolS1 {M : Type} : {k : Nat} → Pool M k → Bool
  | 0, _ => false
  | _ + 1, Sum.inl y => poolS1 y
  | _ + 1, Sum.inr node => node.s1

def poolS2 {M : Type} : {k : Nat} → Pool M k → Bool
  | 0, _ => true
  | _ + 1, Sum.inl y => poolS2 y
  | _ + 1, Sum.inr node => node.s2

/-- Slot evaluation on `Pool M k`: self-slots (`v ≤ node.time`) return the node itself;
    strict future slots (`node.time < v`) return `node.future v J` embedded into `Pool M (k' + 1)`. -/
def poolSlot {M : Type} : {k : Nat} → Nat → Pool M k → Nat → M → Pool M k
  | 0, _, n, _, _ => n
  | _ + 1, t, Sum.inl y, v, J => Sum.inl (poolSlot t y v J)
  | _ + 1, _, Sum.inr node, v, J =>
      if node.time < v then Sum.inl (node.future v J) else Sum.inr node

/-- Positive reading `R^+(X, x, y; (t_0, t_1, t_2))` on `Pool M k`.
    Outside `x, y < Cell(X)`, evaluates to `False` (`labels.tex` lines 29–30). -/
def poolReadPos {M : Type} : {k : Nat} → Pool M k → Pool M k → Pool M k → (Nat → Nat) → Prop
  | 0, _, _, _, _ => False
  | _ + 1, Sum.inl y, x, z, T =>
      CellLt (poolCell x) (poolCell y) ∧ CellLt (poolCell z) (poolCell y) ∧
      poolReadPos y (projOne x) (projOne z) T
  | _ + 1, Sum.inr node, x, z, T =>
      CellLt (poolCell x) node.cell ∧ CellLt (poolCell z) node.cell ∧
      node.curPos (projOne x) (projOne z) (T 1) (T 2)

/-- Negative reading `R^-(X, x, y; (t_0, t_1, t_2))` on `Pool M k`.
    Outside `x, y < Cell(X)`, evaluates to `True` (`labels.tex` lines 29–30). -/
def poolReadNeg {M : Type} : {k : Nat} → Pool M k → Pool M k → Pool M k → (Nat → Nat) → Prop
  | 0, _, _, _, _ => True
  | _ + 1, Sum.inl y, x, z, T =>
      (CellLt (poolCell x) (poolCell y) ∧ CellLt (poolCell z) (poolCell y)) →
      poolReadNeg y (projOne x) (projOne z) T
  | _ + 1, Sum.inr node, x, z, T =>
      (CellLt (poolCell x) node.cell ∧ CellLt (poolCell z) node.cell) →
      node.curNeg (projOne x) (projOne z) (T 1) (T 2)

/-! ### Compatibility of Pool Operations with `embedPool` -/

theorem poolCell_embed {M : Type} {j k : Nat} (h : j ≤ k) (X : Pool M j) :
    poolCell (embedPool h X) = poolCell X := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]; exact ih hjk X
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h]

theorem poolCell_beta {M : Type} (k n : Nat) : poolCell (betaPool (M := M) k n) = .bot := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

theorem poolSlot_beta {M : Type} (k t n v : Nat) (J : M) :
    poolSlot t (betaPool (M := M) k n) v J = betaPool k n := by
  induction k with
  | zero => rfl
  | succ _ ih => dsimp [betaPool, poolSlot]; rw [ih]

theorem poolReadPos_cellLt {M : Type} {k : Nat} {X x y : Pool M k} {T : Nat → Nat}
    (h : poolReadPos X x y T) :
    CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X) := by
  cases k with
  | zero => exact False.elim h
  | succ _ =>
    cases X with
    | inl _ => exact ⟨h.1, h.2.1⟩
    | inr _ => exact ⟨h.1, h.2.1⟩

theorem poolIsBeta_embed {M : Type} {j k : Nat} (h : j ≤ k) (X : Pool M j) :
    poolIsBeta (embedPool h X) = poolIsBeta X := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]; exact ih hjk X
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h]

theorem poolBetaVal_embed {M : Type} {j k : Nat} (h : j ≤ k) (X : Pool M j) :
    poolBetaVal (embedPool h X) = poolBetaVal X := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]; exact ih hjk X
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h]

theorem poolS1_embed {M : Type} {j k : Nat} (h : j ≤ k) (X : Pool M j) :
    poolS1 (embedPool h X) = poolS1 X := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]; exact ih hjk X
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h]

theorem poolS2_embed {M : Type} {j k : Nat} (h : j ≤ k) (X : Pool M j) :
    poolS2 (embedPool h X) = poolS2 X := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]; exact ih hjk X
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h]

theorem poolSlot_embed {M : Type} {j k : Nat} (h : j ≤ k)
    (t : Nat) (X : Pool M j) (v : Nat) (J : M) :
    poolSlot t (embedPool h X) v J = embedPool h (poolSlot t X v J) := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk, embedPool_step h hjk]
      exact congrArg inlPool (ih hjk X)
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h, embedPool_refl h]

theorem poolReadPos_embed {M : Type} {j k : Nat} (h : j ≤ k)
    (X x y : Pool M j) (T : Nat → Nat) :
    poolReadPos (embedPool h X) (embedPool h x) (embedPool h y) T ↔
      poolReadPos X x y T := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    exact Iff.rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk X, embedPool_step h hjk x, embedPool_step h hjk y]
      change (CellLt (poolCell (embedPool hjk x)) (poolCell (embedPool hjk X)) ∧
        CellLt (poolCell (embedPool hjk y)) (poolCell (embedPool hjk X)) ∧
        poolReadPos (embedPool hjk X) (embedPool hjk x) (embedPool hjk y) T) ↔
        poolReadPos X x y T
      rw [poolCell_embed hjk x, poolCell_embed hjk y, poolCell_embed hjk X, ih hjk X x y]
      exact ⟨fun h3 => h3.2.2, fun h3 => ⟨(poolReadPos_cellLt h3).1, (poolReadPos_cellLt h3).2, h3⟩⟩
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h, embedPool_refl h, embedPool_refl h]

theorem poolReadNeg_embed {M : Type} {j k : Nat} (h : j ≤ k)
    (X x y : Pool M j) (T : Nat → Nat) :
    poolReadNeg (embedPool h X) (embedPool h x) (embedPool h y) T ↔
      poolReadNeg X x y T := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    exact Iff.rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk X, embedPool_step h hjk x, embedPool_step h hjk y]
      change ((CellLt (poolCell (embedPool hjk x)) (poolCell (embedPool hjk X)) ∧
        CellLt (poolCell (embedPool hjk y)) (poolCell (embedPool hjk X))) →
        poolReadNeg (embedPool hjk X) (embedPool hjk x) (embedPool hjk y) T) ↔
        poolReadNeg X x y T
      rw [poolCell_embed hjk x, poolCell_embed hjk y, poolCell_embed hjk X, ih hjk X x y]
      constructor
      · intro himp
        by_cases hlt : CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X)
        · exact himp hlt
        · cases j with
          | zero => trivial
          | succ _ =>
            cases X with
            | inl _ => intro hbad; exact False.elim (hlt hbad)
            | inr _ => intro hbad; exact False.elim (hlt hbad)
      · intro hn _; exact hn
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h, embedPool_refl h, embedPool_refl h]

theorem poolReadPos_ext {M : Type} {k : Nat} (X x y : Pool M k) {T₁ T₂ : Nat → Nat}
    (heq : ∀ i, i ≤ 2 → T₁ i = T₂ i) :
    poolReadPos X x y T₁ → poolReadPos X x y T₂ := by
  induction k with
  | zero => intro h; exact h
  | succ k ih =>
    cases X with
    | inl Y =>
      intro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ih Y (projOne x) (projOne y) h3⟩
    | inr node =>
      intro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rwa [← heq 1 (by decide), ← heq 2 (by decide)]

theorem poolReadNeg_ext {M : Type} {k : Nat} (X x y : Pool M k) {T₁ T₂ : Nat → Nat}
    (heq : ∀ i, i ≤ 2 → T₁ i = T₂ i) :
    poolReadNeg X x y T₁ → poolReadNeg X x y T₂ := by
  induction k with
  | zero => intro h; exact h
  | succ k ih =>
    cases X with
    | inl Y =>
      intro h hlt
      exact ih Y (projOne x) (projOne y) (h hlt)
    | inr node =>
      intro h hlt
      have h3 := h hlt
      rwa [← heq 1 (by decide), ← heq 2 (by decide)]

theorem poolReadPos_outside {M : Type} {k : Nat} (X x y : Pool M k) (T : Nat → Nat)
    (hout : ¬ (CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X))) :
    ¬ poolReadPos X x y T := by
  cases k with
  | zero => intro h; exact h
  | succ k =>
    cases X with
    | inl Y =>
      intro ⟨h1, h2, _⟩
      exact hout ⟨h1, h2⟩
    | inr node =>
      intro ⟨h1, h2, _⟩
      exact hout ⟨h1, h2⟩

theorem poolReadNeg_outside {M : Type} {k : Nat} (X x y : Pool M k) (T : Nat → Nat)
    (hout : ¬ (CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X))) :
    poolReadNeg X x y T := by
  cases k with
  | zero => trivial
  | succ k =>
    cases X with
    | inl Y =>
      intro hlt; exact False.elim (hout hlt)
    | inr node =>
      intro hlt; exact False.elim (hout hlt)

/-! ### Stage-Level Qualification, Preorder, and the 3 Enumeration Filters (§6.1) -/

/-- Low qualification `H_X(T) = (K S_1(X)(T), S_2(X)(T))` on `Pool R.M k` (`labels.tex` line 33). -/
def poolLowQual {s : Nat} {R : RowSystem s} (bd : BaseData R) {k : Nat}
    (X : Pool R.M k) (T : Nat → Nat) : Prop :=
  (∀ J : R.M, InAct bd J → R.act J (T 1) < s →
    poolS1 (poolSlot (T 0) X (R.act J (T 0)) J) ≠ true) ∧
  poolS2 X = true

/-- Full qualification `G_X(T) = (H_X(T), E_{Cell(X)}(T))` on `Pool R.M k` (`labels.tex` line 34). -/
def poolFullQual {s : Nat} {R : RowSystem s} (bd : BaseData R) {k : Nat}
    (X : Pool R.M k) (T : Nat → Nat) : Prop :=
  poolLowQual bd X T ∧ CellElig bd (poolCell X) T

/-- Rejection `K R^+(X, x, y; T)` at stage `k` (rank 3). -/
def poolRejectPos {s : Nat} {R : RowSystem s} (bd : BaseData R) {k : Nat}
    (X x y : Pool R.M k) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 3) < s →
    ¬ poolReadPos (poolSlot (T 0) X (R.act J (T 0)) J)
        (poolSlot (T 0) x (R.act J (T 0)) J)
        (poolSlot (T 0) y (R.act J (T 0)) J)
        (actSeq R J T)

/-- Rejection `K R^-(X, x, y; T)` at stage `k` (rank 3). -/
def poolRejectNeg {s : Nat} {R : RowSystem s} (bd : BaseData R) {k : Nat}
    (X x y : Pool R.M k) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 3) < s →
    ¬ poolReadNeg (poolSlot (T 0) X (R.act J (T 0)) J)
        (poolSlot (T 0) x (R.act J (T 0)) J)
        (poolSlot (T 0) y (R.act J (T 0)) J)
        (actSeq R J T)

/-- Within-cell preorder `X ≼ Y` at time `t` relative to a lower-stage legality predicate `Leg`
    (`labels.tex` lines 42–48). -/
def poolPreorder {s : Nat} {R : RowSystem s} (bd : BaseData R) {k : Nat}
    (Leg : Nat → Pool R.M k → Prop) (t : Nat) (X Y : Pool R.M k) : Prop :=
  poolCell X = poolCell Y ∧
  match poolCell X with
  | .bot => poolIsBeta X = true ∧ poolIsBeta Y = true ∧ poolBetaVal X = poolBetaVal Y
  | .pos _ _ =>
      ∀ (v : Nat) (J : R.M), InAct bd J → R.act J t ≤ v → v < s →
        ∀ (T : Nat → Nat), T 0 = v → IsPrefix s 2 T →
          ∀ (x y : Pool R.M k), Leg v x → Leg v y →
            CellLt (poolCell x) (actCell R J (poolCell X)) →
            CellLt (poolCell y) (actCell R J (poolCell X)) →
            (poolReadPos (poolSlot t X v J) x y T → poolReadPos (poolSlot t Y v J) x y T) ∧
            (poolReadNeg (poolSlot t X v J) x y T → poolReadNeg (poolSlot t Y v J) x y T)

/-- Canonical normalization + the 3 enumeration filters for a positive-cell candidate
    `node : PosNode R.M (Pool R.M k)` entering at exact stage `k = posStage s node.time A`
    (`labels.tex` lines 53–81). -/
structure PosNodeLegal {s : Nat} {R : RowSystem s} (bd : BaseData R) (k : Nat)
    (Leg : Nat → Pool R.M k → Prop) (node : PosNode R.M (Pool R.M k)) : Prop where
  /-- Exact stage placement (guarantees canonical uniqueness / duplicate removal). -/
  cell_pos : ∃ p A, node.cell = .pos p A ∧ CellValid bd node.time (.pos p A) ∧
    posStage s node.time A = k
  /-- Canonical normalization outside valid current table domain (for duplicate removal). -/
  norm_cur : ∀ (x y : Pool R.M k) (t1 t2 : Nat),
    ¬ (Leg node.time x ∧ Leg node.time y ∧
        CellLt (poolCell x) node.cell ∧ CellLt (poolCell y) node.cell ∧
        node.time < t1 ∧ t1 < t2 ∧ t2 < s) →
      (node.curPos x y t1 t2 ↔ False) ∧ (node.curNeg x y t1 t2 ↔ True)
  /-- Canonical normalization of out-of-range strict-future slots. -/
  norm_future : ∀ (v : Nat) (J : R.M),
    ¬ (node.time < v ∧ v < s ∧ InAct bd J ∧ R.act J node.time ≤ v) →
      node.future v J = betaPool k 0
  /-- Strict-future slots `(v, J)` (`v > t`) land in legal labels in cell `J c` at time `v`. -/
  future_legal : ∀ (v : Nat) (J : R.M),
    node.time < v → v < s → InAct bd J → R.act J node.time ≤ v →
      Leg v (node.future v J) ∧ poolCell (node.future v J) = actCell R J node.cell
  /-- Filter 1a (`\eqref{slots}` composition & fix laws on `X = Sum.inr node`). -/
  slot_comp_law : ∀ (v w : Nat) (J K : R.M),
    InAct bd J → InAct bd K → R.act J node.time ≤ v → R.act K v ≤ w → w < s →
      poolSlot v (poolSlot node.time (inrPool node) v J) w K =
        poolSlot node.time (inrPool node) w (R.comp K J)
  slot_fix_law : ∀ (v : Nat) (J : R.M),
    InAct bd J → R.Fix J node.time → R.act J node.time ≤ v → v < s →
      poolSlot node.time (inrPool node) v J =
        poolSlot node.time (inrPool node) v R.id
  /-- Filter 1b (bits `S_1, S_2` are rank-0 tests: persist under action & extension). -/
  s1_cov : ∀ (J : R.M), InAct bd J → R.act J node.time < s →
    node.s1 = true →
      poolS1 (poolSlot node.time (inrPool node) (R.act J node.time) J) = true
  s1_up : ∀ (w : Nat), node.time ≤ w → w < s →
    node.s1 = true →
      poolS1 (poolSlot node.time (inrPool node) w R.id) = true
  s2_cov : ∀ (J : R.M), InAct bd J → R.act J node.time < s →
    node.s2 = true →
      poolS2 (poolSlot node.time (inrPool node) (R.act J node.time) J) = true
  s2_up : ∀ (w : Nat), node.time ≤ w → w < s →
    node.s2 = true →
      poolS2 (poolSlot node.time (inrPool node) w R.id) = true
  /-- Filter 1c (`R^+, R^-` are rank-2 tests: covariant under `J` and upward in `T 2`). -/
  read_cov : ∀ (T : Nat → Nat) (J : R.M) (x y : Pool R.M k),
    T 0 = node.time → IsPrefix s 2 T → InAct bd J → R.act J (T 2) < s →
    Leg node.time x → Leg node.time y →
    CellLt (poolCell x) node.cell → CellLt (poolCell y) node.cell →
      (node.curPos x y (T 1) (T 2) →
        poolReadPos (poolSlot node.time (inrPool node) (R.act J node.time) J)
          (inlPool (poolSlot node.time x (R.act J node.time) J))
          (inlPool (poolSlot node.time y (R.act J node.time) J))
          (actSeq R J T)) ∧
      (node.curNeg x y (T 1) (T 2) →
        poolReadNeg (poolSlot node.time (inrPool node) (R.act J node.time) J)
          (inlPool (poolSlot node.time x (R.act J node.time) J))
          (inlPool (poolSlot node.time y (R.act J node.time) J))
          (actSeq R J T))
  read_up : ∀ (t1 t2 w : Nat) (x y : Pool R.M k),
    node.time < t1 → t1 < t2 → t2 ≤ w → w < s →
    Leg node.time x → Leg node.time y →
    CellLt (poolCell x) node.cell → CellLt (poolCell y) node.cell →
      (node.curPos x y t1 t2 → node.curPos x y t1 w) ∧
      (node.curNeg x y t1 t2 → node.curNeg x y t1 w)
  /-- Filter 1d (`R^+, R^-` are increasing in both inputs for the preorder in lower cells). -/
  read_mono : ∀ (t1 t2 : Nat) (x₁ x₂ y₁ y₂ : Pool R.M k),
    node.time < t1 → t1 < t2 → t2 < s →
    Leg node.time x₁ → Leg node.time x₂ → Leg node.time y₁ → Leg node.time y₂ →
    CellLt (poolCell x₁) node.cell → CellLt (poolCell y₁) node.cell →
    poolPreorder bd Leg node.time x₁ x₂ →
    poolPreorder bd Leg node.time y₁ y₂ →
      (node.curPos x₁ y₁ t1 t2 → node.curPos x₂ y₂ t1 t2) ∧
      (node.curNeg x₁ y₁ t1 t2 → node.curNeg x₂ y₂ t1 t2)
  /-- Filter 2 (`\eqref{back}`, `labels.tex` lines 69–75):
      for `Fix(L, a_c)` and `L t ≤ v < s`, `R^ε(X_{v, L}, x, y) → R^ε(X_{v, id}, x, y)`. -/
  back_law : ∀ (p : Nat) (A : Marker6), node.cell = .pos p A →
    ∀ (L : R.M) (v : Nat) (T : Nat → Nat) (x y : Pool R.M k),
      InAct bd L → R.Fix L A.a0 → R.act L node.time ≤ v → v < s →
      T 0 = v → IsPrefix s 2 T →
      Leg v x → Leg v y →
      CellLt (poolCell x) node.cell → CellLt (poolCell y) node.cell →
        (poolReadPos (poolSlot node.time (inrPool node) v L) (inlPool x) (inlPool y) T →
          poolReadPos (poolSlot node.time (inrPool node) v R.id) (inlPool x) (inlPool y) T) ∧
        (poolReadNeg (poolSlot node.time (inrPool node) v L) (inlPool x) (inlPool y) T →
          poolReadNeg (poolSlot node.time (inrPool node) v R.id) (inlPool x) (inlPool y) T)
  /-- Filter 3a (`labels.tex` lines 76–78): on available `T` at `t`, `KR^+` and `KR^-` cannot
      both hold on fully qualified `X, x, y` (outside `x, y < c`, `KR^-` is automatically false). -/
  filter_reject_clash : ∀ (T : Nat → Nat) (x y : Pool R.M k),
    Avail bd T → T 0 = node.time →
    Leg node.time x → Leg node.time y →
    CellLt (poolCell x) node.cell → CellLt (poolCell y) node.cell →
    poolFullQual bd (inrPool node) T →
    poolFullQual bd x T → poolFullQual bd y T →
    poolRejectPos bd (inrPool node) (inlPool x) (inlPool y) T →
    poolRejectNeg bd (inrPool node) (inlPool x) (inlPool y) T → False
  /-- Filter 3b (`labels.tex` lines 78–80): if `T` has an available successor `T → V`,
      `R^+` and `R^-` cannot both hold on fully qualified `X, x, y`. -/
  filter_reading_clash : ∀ (T V : Nat → Nat) (x y : Pool R.M k),
    Avail bd T → Edge R bd.H T V → T 0 = node.time →
    Leg node.time x → Leg node.time y →
    CellLt (poolCell x) node.cell → CellLt (poolCell y) node.cell →
    poolFullQual bd (inrPool node) T →
    poolFullQual bd x T → poolFullQual bd y T →
    node.curPos x y (T 1) (T 2) →
    node.curNeg x y (T 1) (T 2) → False

/-- Stage-by-stage descending label enumeration (`labels.tex` §6.1):
    purely structural recursion on stage budget `k : Nat`, zero circularity! -/
def LegalPool {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    (k : Nat) → Nat → Pool R.M k → Prop
  | 0, t, n => bd.B bd.H < t ∧ t < s ∧ NumPresent bd n t
  | k + 1, t, Sum.inl y => LegalPool bd k t y
  | k + 1, t, Sum.inr node => node.time = t ∧ PosNodeLegal bd k (LegalPool bd k) node

/-- Duplicate removal theorem (`labels.tex` line 81 & `reading.tex` lines 187–190):
    Two legal positive nodes at the same stage `k` with the same time, cell, bits,
    valid current truth tables, and valid strict-future slots are LITERALLY EQUAL (`node₁ = node₂`). -/
theorem posNode_dup_removal {s : Nat} {R : RowSystem s} {bd : BaseData R} {k : Nat}
    {n₁ n₂ : PosNode R.M (Pool R.M k)}
    (h₁ : PosNodeLegal bd k (LegalPool bd k) n₁)
    (h₂ : PosNodeLegal bd k (LegalPool bd k) n₂)
    (ht : n₁.time = n₂.time) (hc : n₁.cell = n₂.cell)
    (hs1 : n₁.s1 = n₂.s1) (hs2 : n₁.s2 = n₂.s2)
    (hcur : ∀ (x y : Pool R.M k) (t1 t2 : Nat),
      LegalPool bd k n₁.time x → LegalPool bd k n₁.time y →
      CellLt (poolCell x) n₁.cell → CellLt (poolCell y) n₁.cell →
      n₁.time < t1 → t1 < t2 → t2 < s →
        (n₁.curPos x y t1 t2 ↔ n₂.curPos x y t1 t2) ∧
        (n₁.curNeg x y t1 t2 ↔ n₂.curNeg x y t1 t2))
    (hfut : ∀ (v : Nat) (J : R.M),
      n₁.time < v → v < s → InAct bd J → R.act J n₁.time ≤ v →
        n₁.future v J = n₂.future v J) :
    n₁ = n₂ := by
  rcases n₁ with ⟨t₁, c₁, b1₁, b2₁, cp₁, cn₁, fut₁⟩
  rcases n₂ with ⟨t₂, c₂, b1₂, b2₂, cp₂, cn₂, fut₂⟩
  dsimp at ht hc hs1 hs2 hcur hfut
  subst ht; subst hc; subst hs1; subst hs2
  have hcp : cp₁ = cp₂ := by
    funext x y t1 t2
    apply propext
    by_cases hdom : LegalPool bd k t₁ x ∧ LegalPool bd k t₁ y ∧
        CellLt (poolCell x) c₁ ∧ CellLt (poolCell y) c₁ ∧
        t₁ < t1 ∧ t1 < t2 ∧ t2 < s
    · exact (hcur x y t1 t2 hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1
        hdom.2.2.2.2.1 hdom.2.2.2.2.2.1 hdom.2.2.2.2.2.2).1
    · exact (h₁.norm_cur x y t1 t2 hdom).1.trans (h₂.norm_cur x y t1 t2 hdom).1.symm
  have hcn : cn₁ = cn₂ := by
    funext x y t1 t2
    apply propext
    by_cases hdom : LegalPool bd k t₁ x ∧ LegalPool bd k t₁ y ∧
        CellLt (poolCell x) c₁ ∧ CellLt (poolCell y) c₁ ∧
        t₁ < t1 ∧ t1 < t2 ∧ t2 < s
    · exact (hcur x y t1 t2 hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1
        hdom.2.2.2.2.1 hdom.2.2.2.2.2.1 hdom.2.2.2.2.2.2).2
    · exact (h₁.norm_cur x y t1 t2 hdom).2.trans (h₂.norm_cur x y t1 t2 hdom).2.symm
  have hfn : fut₁ = fut₂ := by
    funext v J
    by_cases hdom : t₁ < v ∧ v < s ∧ InAct bd J ∧ R.act J t₁ ≤ v
    · exact hfut v J hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2
    · exact (h₁.norm_future v J hdom).trans (h₂.norm_future v J hdom).symm
  subst hcp; subst hcn; subst hfn
  rfl

/-! ### Fundamental Structural Properties of `LegalPool` -/

theorem LegalPool.embed_iff {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {j k : Nat} (h : j ≤ k) (t : Nat) (X : Pool R.M j) :
    LegalPool bd k t (embedPool h X) ↔ LegalPool bd j t X := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    exact Iff.rfl
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [embedPool_step h hjk]
      exact ih hjk X
    · have hj : j = k + 1 := by omega
      subst hj
      rw [embedPool_refl h]

theorem LegalPool.time_bounds {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t : Nat} {X : Pool R.M k} (h : LegalPool bd k t X) :
    bd.B bd.H < t ∧ t < s := by
  induction k generalizing t with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ k ih =>
    cases X with
    | inl y => exact ih h
    | inr node =>
      rcases h with ⟨rfl, hnode⟩
      obtain ⟨p, A, _, hc, _⟩ := hnode.cell_pos
      exact hc.time_bounds

theorem LegalPool.cell_valid {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t : Nat} {X : Pool R.M k} (h : LegalPool bd k t X) :
    CellValid bd t (poolCell X) := by
  induction k generalizing t with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ k ih =>
    cases X with
    | inl y => exact ih h
    | inr node =>
      rcases h with ⟨rfl, hnode⟩
      obtain ⟨p, A, hcell, hc, _⟩ := hnode.cell_pos
      dsimp [poolCell]
      rwa [hcell]

theorem LegalPool.bot_isBeta {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t : Nat} {X : Pool R.M k} (h : LegalPool bd k t X) (hbot : poolCell X = .bot) :
    X = betaPool k (poolBetaVal X) ∧ poolIsBeta X = true := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases X with
    | inl y =>
      obtain ⟨hy, hb⟩ := ih h hbot
      refine ⟨?_, hb⟩
      dsimp [betaPool, poolBetaVal]
      rw [← hy]
    | inr node =>
      rcases h with ⟨_, hnode⟩
      obtain ⟨p, A, hcell, _, _⟩ := hnode.cell_pos
      dsimp [poolCell] at hbot
      rw [hcell] at hbot
      injection hbot

/-- Every legal label at time `t` whose cell has stage `< j` (`j ≤ k`) already lives in `Pool R.M j`! -/
theorem LegalPool.exists_lower {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {j k t : Nat} (hjk : j ≤ k) {X : Pool R.M k} (hX : LegalPool bd k t X)
    (hstage : match poolCell X with
      | .bot => True
      | .pos _ A => posStage s t A < j) :
    ∃ x₀ : Pool R.M j, X = embedPool hjk x₀ ∧ LegalPool bd j t x₀ := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    exact ⟨X, rfl, hX⟩
  | succ k ih =>
    by_cases hjk' : j ≤ k
    · cases X with
      | inl y =>
        obtain ⟨x₀, rfl, hx₀⟩ := ih hjk' hX hstage
        refine ⟨x₀, ?_, hx₀⟩
        exact (embedPool_step hjk hjk' x₀).symm
      | inr node =>
        rcases hX with ⟨rfl, hnode⟩
        obtain ⟨p, A, hcell, _, hpos⟩ := hnode.cell_pos
        dsimp [poolCell] at hstage
        rw [hcell] at hstage
        omega
    · have hj : j = k + 1 := by omega
      subst hj
      exact ⟨X, (embedPool_refl hjk X).symm, hX⟩

theorem LegalPool.proj_roundtrip {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {j k t : Nat} (hjk : j ≤ k) {X : Pool R.M k} (hX : LegalPool bd k t X)
    (hstage : match poolCell X with
      | .bot => True
      | .pos _ A => posStage s t A < j) :
    embedPool hjk (projPool hjk X) = X ∧ LegalPool bd j t (projPool hjk X) := by
  obtain ⟨x₀, rfl, hx₀⟩ := hX.exists_lower hjk hstage
  rw [projPool_embedPool hjk x₀]
  exact ⟨rfl, hx₀⟩

theorem LegalPool.slot_legal {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t v : Nat} {X : Pool R.M k} {J : R.M}
    (hX : LegalPool bd k t X) (hJ : InAct bd J) (hJt : R.act J t ≤ v) (hvs : v < s) :
    LegalPool bd k v (poolSlot t X v J) ∧
    poolCell (poolSlot t X v J) = actCell R J (poolCell X) := by
  induction k generalizing t v J with
  | zero =>
    rcases hX with ⟨hBt, hts, sc, hsc⟩
    have hinfl := R.act_infl J t (by omega)
    dsimp [poolSlot, LegalPool]
    exact ⟨⟨by omega, hvs, sc, by omega⟩, rfl⟩
  | succ k ih =>
    cases X with
    | inl y =>
      exact ih hX hJ hJt hvs
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      obtain ⟨p, A, hcell, hc, _⟩ := hnode.cell_pos
      have hts : node.time < s := hc.time_bounds.2
      have hinfl : node.time ≤ R.act J node.time := R.act_infl J node.time (by omega)
      dsimp [poolSlot]
      by_cases htv : node.time < v
      · simp only [htv, ↓reduceIte]
        exact hnode.future_legal v J htv hvs hJ hJt
      · simp only [htv, ↓reduceIte]
        have hveq : v = node.time := by omega
        subst hveq
        have hJteq : R.act J node.time = node.time := by omega
        have hfix : R.Fix J (node.time + 1) := (R.act_eq_iff_fix_succ J hts).mp hJteq
        have hcell_fix : actCell R J node.cell = node.cell := by
          rw [hcell]
          exact actCell_fix hc (R.fix_mono (by omega) hfix)
        exact ⟨⟨rfl, hnode⟩, hcell_fix.symm⟩

theorem LegalPool.slot_id {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t : Nat} {X : Pool R.M k} (hX : LegalPool bd k t X) :
    poolSlot t X t R.id = X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases X with
    | inl y =>
      dsimp [poolSlot]; rw [ih hX]
    | inr node =>
      rcases hX with ⟨rfl, _⟩
      dsimp [poolSlot]
      have hnot : ¬ (node.time < node.time) := Nat.lt_irrefl _
      simp only [hnot, ↓reduceIte]; rfl

theorem LegalPool.slot_comp {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t v w : Nat} {X : Pool R.M k} {J K : R.M}
    (hX : LegalPool bd k t X) (hJ : InAct bd J) (hK : InAct bd K)
    (hJt : R.act J t ≤ v) (hKv : R.act K v ≤ w) (hws : w < s) :
    poolSlot v (poolSlot t X v J) w K = poolSlot t X w (R.comp K J) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases X with
    | inl y =>
      dsimp [poolSlot]
      rw [ih hX]
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      exact hnode.slot_comp_law v w J K hJ hK hJt hKv hws

theorem LegalPool.slot_fix {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t v : Nat} {X : Pool R.M k} {J : R.M}
    (hX : LegalPool bd k t X) (hJ : InAct bd J) (hfix : R.Fix J t)
    (hJt : R.act J t ≤ v) (hvs : v < s) :
    poolSlot t X v J = poolSlot t X v R.id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases X with
    | inl y =>
      dsimp [poolSlot]
      rw [ih hX]
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      exact hnode.slot_fix_law v J hJ hfix hJt hvs

theorem LegalPool.s1_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t : Nat} {X : Pool R.M k} {J : R.M}
    (hX : LegalPool bd k t X) (hJ : InAct bd J) (hJt : R.act J t < s)
    (hs1 : poolS1 X = true) :
    poolS1 (poolSlot t X (R.act J t) J) = true := by
  induction k with
  | zero => cases hs1
  | succ k ih =>
    cases X with
    | inl y => exact ih hX hs1
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      exact hnode.s1_cov J hJ hJt hs1

theorem LegalPool.s1_up {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t w : Nat} {X : Pool R.M k}
    (hX : LegalPool bd k t X) (htw : t ≤ w) (hws : w < s)
    (hs1 : poolS1 X = true) :
    poolS1 (poolSlot t X w R.id) = true := by
  induction k with
  | zero => cases hs1
  | succ k ih =>
    cases X with
    | inl y => exact ih hX hs1
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      exact hnode.s1_up w htw hws hs1

theorem LegalPool.s2_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t : Nat} {X : Pool R.M k} {J : R.M}
    (hX : LegalPool bd k t X) (hJ : InAct bd J) (hJt : R.act J t < s)
    (hs2 : poolS2 X = true) :
    poolS2 (poolSlot t X (R.act J t) J) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases X with
    | inl y => exact ih hX hs2
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      exact hnode.s2_cov J hJ hJt hs2

theorem LegalPool.s2_up {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t w : Nat} {X : Pool R.M k}
    (hX : LegalPool bd k t X) (htw : t ≤ w) (hws : w < s)
    (hs2 : poolS2 X = true) :
    poolS2 (poolSlot t X w R.id) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases X with
    | inl y => exact ih hX hs2
    | inr node =>
      rcases hX with ⟨rfl, hnode⟩
      exact hnode.s2_up w htw hws hs2

private theorem legalPool_posStage_lt {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t p : Nat} {A : Marker6} {X : Pool R.M k}
    (hX : LegalPool bd k t X) (hc : poolCell X = .pos p A) :
    posStage s t A < k := by
  induction k with
  | zero => injection hc
  | succ k ih =>
    cases X with
    | inl Y =>
      have := ih hX hc; omega
    | inr node =>
      rcases hX with ⟨ht_eq, hnode⟩
      obtain ⟨p0, A0, hc0, _, hpos0⟩ := hnode.cell_pos
      dsimp [poolCell] at hc
      rw [hc0] at hc
      injection hc with _ hA
      subst hA; subst ht_eq
      omega

/-- Preorder compatibility across `embedPool`: comparing two stage-`j` legal labels in `Pool R.M j`
    is equivalent to comparing their embeddings in `Pool R.M k` (`j ≤ k`)! -/
theorem poolPreorder_embed_iff {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {j k t : Nat} (hjk : j ≤ k) {X Y : Pool R.M j}
    (hX : LegalPool bd j t X) (_hY : LegalPool bd j t Y)
    (hstage : match poolCell X with
      | .bot => True
      | .pos _ A => posStage s t A ≤ j) :
    poolPreorder bd (LegalPool bd k) t (embedPool hjk X) (embedPool hjk Y) ↔
      poolPreorder bd (LegalPool bd j) t X Y := by
  dsimp [poolPreorder]
  rw [poolCell_embed hjk X, poolCell_embed hjk Y]
  cases hcell : poolCell X with
  | bot =>
    rw [poolIsBeta_embed hjk X, poolIsBeta_embed hjk Y,
      poolBetaVal_embed hjk X, poolBetaVal_embed hjk Y]
  | pos p A =>
    rw [hcell] at hstage
    have hcValid : CellValid bd t (.pos p A) := by
      have := hX.cell_valid; rwa [hcell] at this
    have hts : t < s := hcValid.time_bounds.2
    constructor
    · intro ⟨hceq, hall⟩
      refine ⟨hceq, ?_⟩
      intro v J hJ hJt hvs T hT0 hpre x y hx hy hcx hcy
      have h1 := poolReadPos_embed hjk (poolSlot t X v J) x y T
      have h2 := poolReadPos_embed hjk (poolSlot t Y v J) x y T
      have h3 := poolReadNeg_embed hjk (poolSlot t X v J) x y T
      have h4 := poolReadNeg_embed hjk (poolSlot t Y v J) x y T
      have hx' : LegalPool bd k v (embedPool hjk x) := (LegalPool.embed_iff hjk v x).mpr hx
      have hy' : LegalPool bd k v (embedPool hjk y) := (LegalPool.embed_iff hjk v y).mpr hy
      have hcx' : CellLt (poolCell (embedPool hjk x)) (actCell R J (.pos p A)) := by
        rwa [poolCell_embed hjk x]
      have hcy' : CellLt (poolCell (embedPool hjk y)) (actCell R J (.pos p A)) := by
        rwa [poolCell_embed hjk y]
      have ⟨hp, hn⟩ := hall v J hJ hJt hvs T hT0 hpre _ _ hx' hy' hcx' hcy'
      rw [poolSlot_embed, poolSlot_embed] at hp hn
      exact ⟨fun h => h2.mp (hp (h1.mpr h)), fun h => h4.mp (hn (h3.mpr h))⟩
    · intro ⟨hceq, hall⟩
      refine ⟨hceq, ?_⟩
      intro v J hJ hJt hvs T hT0 hpre x y hx hy hcx hcy
      have hinfl : t ≤ R.act J t := R.act_infl J t (by omega)
      have hstage_lower : ∀ z : Pool R.M k, LegalPool bd k v z →
          CellLt (poolCell z) (actCell R J (.pos p A)) →
          (match poolCell z with | .bot => True | .pos _ Az => posStage s v Az < j) := by
        intro z hz hcz
        cases hcz_eq : poolCell z with
        | bot => trivial
        | pos pz Az =>
          have hzValid : CellValid bd v (.pos pz Az) := by
            have := hz.cell_valid; rwa [hcz_eq] at this
          rw [hcz_eq] at hcz
          by_cases htv : t < v
          · have hlt := posStage_lt_of_gt_time hcValid hzValid htv
            omega
          · have hveq : v = t := by omega
            dsimp
            rw [hveq] at hzValid ⊢
            have hJteq : R.act J t = t := by omega
            have hfix : R.Fix J (t + 1) := (R.act_eq_iff_fix_succ J hts).mp hJteq
            have hJc_eq : actCell R J (.pos p A) = .pos p A :=
              actCell_fix hcValid (R.fix_mono (by omega) hfix)
            rw [hJc_eq] at hcz
            have hlt := posStage_lt_of_cellLt hzValid hcValid hcz
            omega
      obtain ⟨x₀, rfl, hx₀⟩ := hx.exists_lower hjk (hstage_lower x hx hcx)
      obtain ⟨y₀, rfl, hy₀⟩ := hy.exists_lower hjk (hstage_lower y hy hcy)
      rw [poolCell_embed hjk x₀] at hcx
      rw [poolCell_embed hjk y₀] at hcy
      have ⟨hp, hn⟩ := hall v J hJ hJt hvs T hT0 hpre x₀ y₀ hx₀ hy₀ hcx hcy
      rw [poolSlot_embed hjk t X v J, poolSlot_embed hjk t Y v J]
      have h1 := poolReadPos_embed hjk (poolSlot t X v J) x₀ y₀ T
      have h2 := poolReadPos_embed hjk (poolSlot t Y v J) x₀ y₀ T
      have h3 := poolReadNeg_embed hjk (poolSlot t X v J) x₀ y₀ T
      have h4 := poolReadNeg_embed hjk (poolSlot t Y v J) x₀ y₀ T
      exact ⟨fun h => h2.mpr (hp (h1.mp h)), fun h => h4.mpr (hn (h3.mp h))⟩

/-! ### Stage-General Reading Laws (`cov`, `up`, `mono`, `back`) -/

private theorem lower_stage_lt_of_pos {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t p : Nat} {A : Marker6} {z : Pool R.M (k + 1)}
    (hc : CellValid bd t (.pos p A)) (hpos : posStage s t A = k)
    (hz : LegalPool bd (k + 1) t z) (hlt : CellLt (poolCell z) (.pos p A)) :
    match poolCell z with | .bot => True | .pos _ Az => posStage s t Az < k := by
  cases hcz : poolCell z with
  | bot => trivial
  | pos pz Az =>
    have hzValid : CellValid bd t (.pos pz Az) := by
      have := hz.cell_valid; rwa [hcz] at this
    rw [hcz] at hlt
    have := posStage_lt_of_cellLt hzValid hc hlt
    omega

theorem LegalPool.read_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k : Nat} {X x y : Pool R.M k} {T : Nat → Nat} {J : R.M}
    (hpre : IsPrefix s 2 T)
    (hX : LegalPool bd k (T 0) X) (hx : LegalPool bd k (T 0) x) (hy : LegalPool bd k (T 0) y)
    (hJ : InAct bd J) (hJT2 : R.act J (T 2) < s) :
    (poolReadPos X x y T →
      poolReadPos (poolSlot (T 0) X (R.act J (T 0)) J)
        (poolSlot (T 0) x (R.act J (T 0)) J)
        (poolSlot (T 0) y (R.act J (T 0)) J)
        (actSeq R J T)) ∧
    (poolReadNeg X x y T →
      poolReadNeg (poolSlot (T 0) X (R.act J (T 0)) J)
        (poolSlot (T 0) x (R.act J (T 0)) J)
        (poolSlot (T 0) y (R.act J (T 0)) J)
        (actSeq R J T)) := by
  induction k with
  | zero => exact ⟨fun h => h, fun _ => trivial⟩
  | succ k ih =>
    have hJT0_s : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le 2) (Nat.le_refl 2))
        (by have := hpre.2; omega)
      omega
    have ⟨_, hcX_act⟩ := hX.slot_legal hJ (Nat.le_refl _) hJT0_s
    have ⟨_, hcx_act⟩ := hx.slot_legal hJ (Nat.le_refl _) hJT0_s
    have ⟨_, hcy_act⟩ := hy.slot_legal hJ (Nat.le_refl _) hJT0_s
    have hlt_x_iff :
        CellLt (poolCell (poolSlot (T 0) x (R.act J (T 0)) J))
          (poolCell (poolSlot (T 0) X (R.act J (T 0)) J)) ↔
        CellLt (poolCell x) (poolCell X) := by
      rw [hcx_act, hcX_act]
      exact cellLt_act_iff hx.cell_valid hX.cell_valid hJT0_s
    have hlt_y_iff :
        CellLt (poolCell (poolSlot (T 0) y (R.act J (T 0)) J))
          (poolCell (poolSlot (T 0) X (R.act J (T 0)) J)) ↔
        CellLt (poolCell y) (poolCell X) := by
      rw [hcy_act, hcX_act]
      exact cellLt_act_iff hy.cell_valid hX.cell_valid hJT0_s
    by_cases hrange : CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X)
    · have hemb_eq : ∀ z : Pool R.M k, inlPool z = embedPool (Nat.le_succ k) z := by
        intro z; rw [embedPool_succ (Nat.le_refl k), embedPool_refl]
      cases X with
      | inl Y =>
        have hY : LegalPool bd k (T 0) Y := hX
        cases hcellY : poolCell Y with
        | bot =>
          have hr1 := hrange.1; dsimp [poolCell] at hr1; rw [hcellY] at hr1
          exact False.elim hr1
        | pos p A =>
          have hYvalid : CellValid bd (T 0) (.pos p A) := by
            have := hY.cell_valid; rwa [hcellY] at this
          have hYstage : posStage s (T 0) A < k := legalPool_posStage_lt hY hcellY
          have hx_st : match poolCell x with | .bot => True | .pos _ Ax => posStage s (T 0) Ax < k := by
            cases hcx : poolCell x with
            | bot => trivial
            | pos px Ax =>
              have hxv : CellValid bd (T 0) (.pos px Ax) := by have := hx.cell_valid; rwa [hcx] at this
              have hlt1 : CellLt (.pos px Ax) (.pos p A) := by
                have hr1 := hrange.1; dsimp [poolCell] at hr1; rwa [hcx, hcellY] at hr1
              have := posStage_lt_of_cellLt hxv hYvalid hlt1; omega
          have hy_st : match poolCell y with | .bot => True | .pos _ Ay => posStage s (T 0) Ay < k := by
            cases hcy : poolCell y with
            | bot => trivial
            | pos py Ay =>
              have hyv : CellValid bd (T 0) (.pos py Ay) := by have := hy.cell_valid; rwa [hcy] at this
              have hlt2 : CellLt (.pos py Ay) (.pos p A) := by
                have hr2 := hrange.2; dsimp [poolCell] at hr2; rwa [hcy, hcellY] at hr2
              have := posStage_lt_of_cellLt hyv hYvalid hlt2; omega
          obtain ⟨x₀, rfl, hx₀⟩ := hx.exists_lower (Nat.le_succ k) hx_st
          obtain ⟨y₀, rfl, hy₀⟩ := hy.exists_lower (Nat.le_succ k) hy_st
          have ⟨hp0, hn0⟩ := ih hY hx₀ hy₀
          change (poolReadPos (inlPool Y) (embedPool (Nat.le_succ k) x₀) (embedPool (Nat.le_succ k) y₀) T →
            poolReadPos (inlPool (poolSlot (T 0) Y (R.act J (T 0)) J))
              (poolSlot (T 0) (embedPool (Nat.le_succ k) x₀) (R.act J (T 0)) J)
              (poolSlot (T 0) (embedPool (Nat.le_succ k) y₀) (R.act J (T 0)) J) (actSeq R J T)) ∧
            (poolReadNeg (inlPool Y) (embedPool (Nat.le_succ k) x₀) (embedPool (Nat.le_succ k) y₀) T →
            poolReadNeg (inlPool (poolSlot (T 0) Y (R.act J (T 0)) J))
              (poolSlot (T 0) (embedPool (Nat.le_succ k) x₀) (R.act J (T 0)) J)
              (poolSlot (T 0) (embedPool (Nat.le_succ k) y₀) (R.act J (T 0)) J) (actSeq R J T))
          rw [hemb_eq Y, hemb_eq (poolSlot (T 0) Y (R.act J (T 0)) J),
            poolSlot_embed (Nat.le_succ k) (T 0) x₀, poolSlot_embed (Nat.le_succ k) (T 0) y₀]
          have eP1 := poolReadPos_embed (Nat.le_succ k) Y x₀ y₀ T
          have eP2 := poolReadPos_embed (Nat.le_succ k)
            (poolSlot (T 0) Y (R.act J (T 0)) J)
            (poolSlot (T 0) x₀ (R.act J (T 0)) J)
            (poolSlot (T 0) y₀ (R.act J (T 0)) J) (actSeq R J T)
          have eN1 := poolReadNeg_embed (Nat.le_succ k) Y x₀ y₀ T
          have eN2 := poolReadNeg_embed (Nat.le_succ k)
            (poolSlot (T 0) Y (R.act J (T 0)) J)
            (poolSlot (T 0) x₀ (R.act J (T 0)) J)
            (poolSlot (T 0) y₀ (R.act J (T 0)) J) (actSeq R J T)
          exact ⟨fun h => eP2.mpr (hp0 (eP1.mp h)), fun h => eN2.mpr (hn0 (eN1.mp h))⟩
      | inr node =>
        rcases hX with ⟨ht_eq, hnode⟩
        obtain ⟨p, A, hcell, hc, hpos⟩ := hnode.cell_pos
        rw [ht_eq] at hpos
        have hc' : CellValid bd (T 0) (.pos p A) := by rwa [← ht_eq]
        have hr1 : CellLt (poolCell x) (.pos p A) := by
          have h := hrange.1; dsimp [poolCell] at h; rwa [hcell] at h
        have hr2 : CellLt (poolCell y) (.pos p A) := by
          have h := hrange.2; dsimp [poolCell] at h; rwa [hcell] at h
        obtain ⟨x₀, rfl, hx₀⟩ := hx.exists_lower (Nat.le_succ k) (lower_stage_lt_of_pos hc' hpos hx hr1)
        obtain ⟨y₀, rfl, hy₀⟩ := hy.exists_lower (Nat.le_succ k) (lower_stage_lt_of_pos hc' hpos hy hr2)
        have hcx₀ : CellLt (poolCell x₀) node.cell := by
          rw [poolCell_embed (Nat.le_succ k) x₀, ← hcell] at hr1; exact hr1
        have hcy₀ : CellLt (poolCell y₀) node.cell := by
          rw [poolCell_embed (Nat.le_succ k) y₀, ← hcell] at hr2; exact hr2
        rw [← hemb_eq x₀, ← hemb_eq y₀]
        have ⟨hcovP, hcovN⟩ := hnode.read_cov T J x₀ y₀ ht_eq.symm hpre hJ hJT2
          (by rwa [ht_eq]) (by rwa [ht_eq]) hcx₀ hcy₀
        rw [ht_eq] at hcovP hcovN
        exact ⟨fun ⟨_, _, hcur⟩ => hcovP hcur, fun hneg => hcovN (hneg ⟨hcx₀, hcy₀⟩)⟩
    · have houtJ :
          ¬ (CellLt (poolCell (poolSlot (T 0) x (R.act J (T 0)) J))
              (poolCell (poolSlot (T 0) X (R.act J (T 0)) J)) ∧
             CellLt (poolCell (poolSlot (T 0) y (R.act J (T 0)) J))
              (poolCell (poolSlot (T 0) X (R.act J (T 0)) J))) := by
        rw [hlt_x_iff, hlt_y_iff]; exact hrange
      exact ⟨fun hp => False.elim (poolReadPos_outside X x y T hrange hp),
        fun _ => poolReadNeg_outside _ _ _ _ houtJ⟩

theorem LegalPool.read_up {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k : Nat} {X x y : Pool R.M k} {T : Nat → Nat} {w : Nat}
    (hpre : IsPrefix s 2 T) (htw : T 2 ≤ w) (hws : w < s)
    (hX : LegalPool bd k (T 0) X) :
    (poolReadPos X x y T → poolReadPos X x y (setAt T 2 w)) ∧
    (poolReadNeg X x y T → poolReadNeg X x y (setAt T 2 w)) := by
  induction k with
  | zero => exact ⟨fun h => h, fun h => h⟩
  | succ k ih =>
    cases X with
    | inl Y =>
      have ⟨hp, hn⟩ := ih hX (x := projOne x) (y := projOne y)
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hp h3⟩, fun h hlt => hn (h hlt)⟩
    | inr node =>
      rcases hX with ⟨ht_eq, hnode⟩
      have h01 : node.time < T 1 := by rw [ht_eq]; exact hpre.1 0 (by decide)
      have h12 : T 1 < T 2 := hpre.1 1 (by decide)
      constructor
      · intro ⟨hcx, hcy, hcur⟩
        refine ⟨hcx, hcy, ?_⟩
        simp only [setAt, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
        by_cases hleg : LegalPool bd k node.time (projOne x) ∧ LegalPool bd k node.time (projOne y) ∧
            CellLt (poolCell (projOne x)) node.cell ∧ CellLt (poolCell (projOne y)) node.cell
        · exact (hnode.read_up (T 1) (T 2) w (projOne x) (projOne y)
            h01 h12 htw hws hleg.1 hleg.2.1 hleg.2.2.1 hleg.2.2.2).1 hcur
        · exfalso
          exact (hnode.norm_cur (projOne x) (projOne y) (T 1) (T 2) (by
            intro ⟨h1, h2, h3, h4, _⟩; exact hleg ⟨h1, h2, h3, h4⟩)).1.mp hcur
      · intro hneg ⟨hcx, hcy⟩
        have hcur := hneg ⟨hcx, hcy⟩
        simp only [setAt, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
        by_cases hleg : LegalPool bd k node.time (projOne x) ∧ LegalPool bd k node.time (projOne y) ∧
            CellLt (poolCell (projOne x)) node.cell ∧ CellLt (poolCell (projOne y)) node.cell
        · exact (hnode.read_up (T 1) (T 2) w (projOne x) (projOne y)
            h01 h12 htw hws hleg.1 hleg.2.1 hleg.2.2.1 hleg.2.2.2).2 hcur
        · exact (hnode.norm_cur (projOne x) (projOne y) (T 1) w (by
            intro ⟨h1, h2, h3, h4, _⟩; exact hleg ⟨h1, h2, h3, h4⟩)).2.mpr trivial

theorem LegalPool.read_mono_inputs {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k : Nat} {X x₁ x₂ y₁ y₂ : Pool R.M k} {T : Nat → Nat}
    (hpre : IsPrefix s 2 T)
    (hX : LegalPool bd k (T 0) X)
    (hx₁ : LegalPool bd k (T 0) x₁) (hx₂ : LegalPool bd k (T 0) x₂)
    (hy₁ : LegalPool bd k (T 0) y₁) (hy₂ : LegalPool bd k (T 0) y₂)
    (hlex : poolPreorder bd (LegalPool bd k) (T 0) x₁ x₂)
    (hley : poolPreorder bd (LegalPool bd k) (T 0) y₁ y₂) :
    (poolReadPos X x₁ y₁ T → poolReadPos X x₂ y₂ T) ∧
    (poolReadNeg X x₁ y₁ T → poolReadNeg X x₂ y₂ T) := by
  induction k with
  | zero => exact ⟨fun h => h, fun h => h⟩
  | succ k ih =>
    have hcx_eq : poolCell x₁ = poolCell x₂ := hlex.1
    have hcy_eq : poolCell y₁ = poolCell y₂ := hley.1
    by_cases hrange : CellLt (poolCell x₁) (poolCell X) ∧ CellLt (poolCell y₁) (poolCell X)
    · have hrange₂ : CellLt (poolCell x₂) (poolCell X) ∧ CellLt (poolCell y₂) (poolCell X) := by
        rwa [← hcx_eq, ← hcy_eq]
      have hemb_eq : ∀ z : Pool R.M k, inlPool z =
          embedPool (Nat.le_succ k) z := by
        intro z; rw [embedPool_succ (Nat.le_refl k), embedPool_refl]
      cases X with
      | inl Y =>
        have hY : LegalPool bd k (T 0) Y := hX
        cases hcellY : poolCell Y with
        | bot =>
          have hr1 := hrange.1; dsimp [poolCell] at hr1; rw [hcellY] at hr1
          exact False.elim hr1
        | pos p A =>
          have hYvalid : CellValid bd (T 0) (.pos p A) := by
            have := hY.cell_valid; rwa [hcellY] at this
          have hYst : posStage s (T 0) A < k := legalPool_posStage_lt hY hcellY
          have hlow : ∀ z : Pool R.M (k + 1), LegalPool bd (k + 1) (T 0) z →
              CellLt (poolCell z) (.pos p A) →
              (match poolCell z with | .bot => True | .pos _ Az => posStage s (T 0) Az < k) := by
            intro z hz hlt
            cases hcz : poolCell z with
            | bot => trivial
            | pos pz Az =>
              have hzv : CellValid bd (T 0) (.pos pz Az) := by have := hz.cell_valid; rwa [hcz] at this
              rw [hcz] at hlt
              have := posStage_lt_of_cellLt hzv hYvalid hlt
              omega
          have hr1 : CellLt (poolCell x₁) (.pos p A) := by
            have h := hrange.1; dsimp [poolCell] at h; rwa [hcellY] at h
          have hr2 : CellLt (poolCell y₁) (.pos p A) := by
            have h := hrange.2; dsimp [poolCell] at h; rwa [hcellY] at h
          obtain ⟨x₁0, rfl, hx₁0⟩ := hx₁.exists_lower (Nat.le_succ k) (hlow x₁ hx₁ hr1)
          obtain ⟨x₂0, rfl, hx₂0⟩ := hx₂.exists_lower (Nat.le_succ k) (hlow x₂ hx₂ (by rwa [← hcx_eq]))
          obtain ⟨y₁0, rfl, hy₁0⟩ := hy₁.exists_lower (Nat.le_succ k) (hlow y₁ hy₁ hr2)
          obtain ⟨y₂0, rfl, hy₂0⟩ := hy₂.exists_lower (Nat.le_succ k) (hlow y₂ hy₂ (by rwa [← hcy_eq]))
          have hst_x : match poolCell x₁0 with | .bot => True | .pos _ Ax => posStage s (T 0) Ax ≤ k := by
            cases hcx0 : poolCell x₁0 with
            | bot => trivial
            | pos px Ax =>
              have hxv : CellValid bd (T 0) (.pos px Ax) := by have := hx₁0.cell_valid; rwa [hcx0] at this
              have hlt0 : CellLt (.pos px Ax) (.pos p A) := by
                rwa [poolCell_embed (Nat.le_succ k) x₁0, hcx0] at hr1
              have := posStage_lt_of_cellLt hxv hYvalid hlt0; omega
          have hst_y : match poolCell y₁0 with | .bot => True | .pos _ Ay => posStage s (T 0) Ay ≤ k := by
            cases hcy0 : poolCell y₁0 with
            | bot => trivial
            | pos py Ay =>
              have hyv : CellValid bd (T 0) (.pos py Ay) := by have := hy₁0.cell_valid; rwa [hcy0] at this
              have hlt0 : CellLt (.pos py Ay) (.pos p A) := by
                rwa [poolCell_embed (Nat.le_succ k) y₁0, hcy0] at hr2
              have := posStage_lt_of_cellLt hyv hYvalid hlt0; omega
          have hlex0 := (poolPreorder_embed_iff (Nat.le_succ k) hx₁0 hx₂0 hst_x).mp hlex
          have hley0 := (poolPreorder_embed_iff (Nat.le_succ k) hy₁0 hy₂0 hst_y).mp hley
          have ⟨hp0, hn0⟩ := ih hY hx₁0 hx₂0 hy₁0 hy₂0 hlex0 hley0
          change (poolReadPos (inlPool Y) _ _ T → poolReadPos (inlPool Y) _ _ T) ∧
            (poolReadNeg (inlPool Y) _ _ T → poolReadNeg (inlPool Y) _ _ T)
          rw [hemb_eq Y]
          have eP1 := poolReadPos_embed (Nat.le_succ k) Y x₁0 y₁0 T
          have eP2 := poolReadPos_embed (Nat.le_succ k) Y x₂0 y₂0 T
          have eN1 := poolReadNeg_embed (Nat.le_succ k) Y x₁0 y₁0 T
          have eN2 := poolReadNeg_embed (Nat.le_succ k) Y x₂0 y₂0 T
          exact ⟨fun h => eP2.mpr (hp0 (eP1.mp h)), fun h => eN2.mpr (hn0 (eN1.mp h))⟩
      | inr node =>
        rcases hX with ⟨ht_eq, hnode⟩
        obtain ⟨p, A, hcell, _, hpos⟩ := hnode.cell_pos
        rw [ht_eq] at hpos
        have hr1 : CellLt (poolCell x₁) (.pos p A) := by
          have h := hrange.1; dsimp [poolCell] at h; rwa [hcell] at h
        have hr2 : CellLt (poolCell y₁) (.pos p A) := by
          have h := hrange.2; dsimp [poolCell] at h; rwa [hcell] at h
        have hc' : CellValid bd (T 0) (.pos p A) := by
          obtain ⟨p0, A0, hc0, hv0, _⟩ := hnode.cell_pos
          rw [hcell] at hc0; injection hc0 with hp0 hA0; subst hp0; subst hA0; rwa [← ht_eq]
        obtain ⟨x₁0, rfl, hx₁0⟩ := hx₁.exists_lower (Nat.le_succ k)
          (lower_stage_lt_of_pos hc' hpos hx₁ hr1)
        obtain ⟨x₂0, rfl, hx₂0⟩ := hx₂.exists_lower (Nat.le_succ k)
          (lower_stage_lt_of_pos hc' hpos hx₂ (by rwa [← hcx_eq]))
        obtain ⟨y₁0, rfl, hy₁0⟩ := hy₁.exists_lower (Nat.le_succ k)
          (lower_stage_lt_of_pos hc' hpos hy₁ hr2)
        obtain ⟨y₂0, rfl, hy₂0⟩ := hy₂.exists_lower (Nat.le_succ k)
          (lower_stage_lt_of_pos hc' hpos hy₂ (by rwa [← hcy_eq]))
        have hst_x : match poolCell x₁0 with | .bot => True | .pos _ Ax => posStage s (T 0) Ax ≤ k := by
          cases hcx0 : poolCell x₁0 with
          | bot => trivial
          | pos px Ax =>
            have hxv : CellValid bd (T 0) (.pos px Ax) := by have := hx₁0.cell_valid; rwa [hcx0] at this
            have hlt0 : CellLt (.pos px Ax) (.pos p A) := by
              rwa [poolCell_embed (Nat.le_succ k) x₁0, hcx0] at hr1
            have := posStage_lt_of_cellLt hxv hc' hlt0; omega
        have hst_y : match poolCell y₁0 with | .bot => True | .pos _ Ay => posStage s (T 0) Ay ≤ k := by
          cases hcy0 : poolCell y₁0 with
          | bot => trivial
          | pos py Ay =>
            have hyv : CellValid bd (T 0) (.pos py Ay) := by have := hy₁0.cell_valid; rwa [hcy0] at this
            have hlt0 : CellLt (.pos py Ay) (.pos p A) := by
              rwa [poolCell_embed (Nat.le_succ k) y₁0, hcy0] at hr2
            have := posStage_lt_of_cellLt hyv hc' hlt0; omega
        have hlex0 := (poolPreorder_embed_iff (Nat.le_succ k) hx₁0 hx₂0 hst_x).mp hlex
        have hley0 := (poolPreorder_embed_iff (Nat.le_succ k) hy₁0 hy₂0 hst_y).mp hley
        rw [← hemb_eq x₁0, ← hemb_eq x₂0, ← hemb_eq y₁0, ← hemb_eq y₂0] at *
        have h01 : node.time < T 1 := by rw [ht_eq]; exact hpre.1 0 (by decide)
        have h12 : T 1 < T 2 := hpre.1 1 (by decide)
        have h2s : T 2 < s := hpre.2
        have ⟨hmP, hmN⟩ := hnode.read_mono (T 1) (T 2) x₁0 x₂0 y₁0 y₂0 h01 h12 h2s
          (by rwa [ht_eq]) (by rwa [ht_eq]) (by rwa [ht_eq]) (by rwa [ht_eq])
          hrange.1 hrange.2 (by rwa [ht_eq]) (by rwa [ht_eq])
        exact ⟨fun ⟨_, _, h3⟩ => ⟨hrange₂.1, hrange₂.2, hmP h3⟩,
          fun hn _ => hmN (hn hrange)⟩
    · have hrange₂ : ¬ (CellLt (poolCell x₂) (poolCell X) ∧ CellLt (poolCell y₂) (poolCell X)) := by
        rwa [← hcx_eq, ← hcy_eq]
      exact ⟨fun hp => False.elim (poolReadPos_outside X x₁ y₁ T hrange hp),
        fun _ => poolReadNeg_outside X x₂ y₂ T hrange₂⟩

theorem LegalPool.back_law {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k t p : Nat} {A : Marker6} {X x y : Pool R.M k}
    {L : R.M} {v : Nat} {T : Nat → Nat}
    (hX : LegalPool bd k t X) (hcell : poolCell X = .pos p A)
    (hL : InAct bd L) (hfixL : R.Fix L A.a0) (hLt : R.act L t ≤ v) (hvs : v < s)
    (hT0 : T 0 = v) (hpre : IsPrefix s 2 T)
    (hx : LegalPool bd k v x) (hy : LegalPool bd k v y) :
    (poolReadPos (poolSlot t X v L) x y T → poolReadPos (poolSlot t X v R.id) x y T) ∧
    (poolReadNeg (poolSlot t X v L) x y T → poolReadNeg (poolSlot t X v R.id) x y T) := by
  induction k with
  | zero => injection hcell
  | succ k ih =>
    have hcValid : CellValid bd t (.pos p A) := by have := hX.cell_valid; rwa [hcell] at this
    have hts : t < s := hcValid.time_bounds.2
    have htv : t ≤ v := by have := R.act_infl L t (by omega); omega
    have ⟨_, hcXL⟩ := hX.slot_legal hL hLt hvs
    have ⟨_, hcXid⟩ := hX.slot_legal (InAct.id bd) (by rw [R.act_id t (by omega)]; exact htv) hvs
    rw [hcell] at hcXL hcXid
    have hcXid' : poolCell (poolSlot t X v R.id) = .pos p A := by
      rw [hcXid, actCell_id hcValid]
    have hlt_x_iff : CellLt (poolCell x) (poolCell (poolSlot t X v L)) ↔
        CellLt (poolCell x) (.pos p A) := by
      rw [hcXL]; exact cellLt_fix_ac_iff hcValid hfixL (poolCell x)
    have hlt_y_iff : CellLt (poolCell y) (poolCell (poolSlot t X v L)) ↔
        CellLt (poolCell y) (.pos p A) := by
      rw [hcXL]; exact cellLt_fix_ac_iff hcValid hfixL (poolCell y)
    by_cases hrange : CellLt (poolCell x) (.pos p A) ∧ CellLt (poolCell y) (.pos p A)
    · have hst_v : ∀ z : Pool R.M (k + 1), LegalPool bd (k + 1) v z →
          CellLt (poolCell z) (.pos p A) → posStage s t A ≤ k →
          (match poolCell z with | .bot => True | .pos _ Az => posStage s v Az < k) := by
        intro z hz hcz hAk
        cases hcz_eq : poolCell z with
        | bot => trivial
        | pos pz Az =>
          have hzv : CellValid bd v (.pos pz Az) := by have := hz.cell_valid; rwa [hcz_eq] at this
          rw [hcz_eq] at hcz
          by_cases htv_lt : t < v
          · have := posStage_lt_of_gt_time hcValid hzv htv_lt; omega
          · have hveq : v = t := by omega
            rw [hveq] at hzv ⊢
            have := posStage_lt_of_cellLt hzv hcValid hcz; omega
      cases X with
      | inl Y =>
        have hY : LegalPool bd k t Y := hX
        have hYst : posStage s t A < k := legalPool_posStage_lt hY hcell
        obtain ⟨x₀, rfl, hx₀⟩ := hx.exists_lower (Nat.le_succ k)
          (hst_v x hx hrange.1 (Nat.le_of_lt hYst))
        obtain ⟨y₀, rfl, hy₀⟩ := hy.exists_lower (Nat.le_succ k)
          (hst_v y hy hrange.2 (Nat.le_of_lt hYst))
        have ⟨hp0, hn0⟩ := ih hY hcell hx₀ hy₀
        have hemb_eq : ∀ z : Pool R.M k, inlPool z = embedPool (Nat.le_succ k) z := by
          intro z; rw [embedPool_succ (Nat.le_refl k), embedPool_refl]
        change (poolReadPos (poolSlot t (inlPool Y) v L) _ _ T →
          poolReadPos (poolSlot t (inlPool Y) v R.id) _ _ T) ∧
          (poolReadNeg (poolSlot t (inlPool Y) v L) _ _ T →
          poolReadNeg (poolSlot t (inlPool Y) v R.id) _ _ T)
        rw [hemb_eq Y, poolSlot_embed (Nat.le_succ k) t Y v L,
          poolSlot_embed (Nat.le_succ k) t Y v R.id]
        have h1 := poolReadPos_embed (Nat.le_succ k) (poolSlot t Y v L) x₀ y₀ T
        have h2 := poolReadPos_embed (Nat.le_succ k) (poolSlot t Y v R.id) x₀ y₀ T
        have h3 := poolReadNeg_embed (Nat.le_succ k) (poolSlot t Y v L) x₀ y₀ T
        have h4 := poolReadNeg_embed (Nat.le_succ k) (poolSlot t Y v R.id) x₀ y₀ T
        exact ⟨fun h => h2.mpr (hp0 (h1.mp h)), fun h => h4.mpr (hn0 (h3.mp h))⟩
      | inr node =>
        rcases hX with ⟨ht_eq, hnode⟩
        obtain ⟨p0, A0, hc0, _, hpos0⟩ := hnode.cell_pos
        dsimp [poolCell] at hcell
        have hceq : node.cell = .pos p A := hcell
        rw [hc0] at hcell
        injection hcell with hp_eq hA_eq
        subst hp_eq; subst hA_eq; subst ht_eq
        obtain ⟨x₀, rfl, hx₀⟩ := hx.exists_lower (Nat.le_succ k)
          (hst_v x hx hrange.1 (by omega))
        obtain ⟨y₀, rfl, hy₀⟩ := hy.exists_lower (Nat.le_succ k)
          (hst_v y hy hrange.2 (by omega))
        have hemb_eq : ∀ z : Pool R.M k, inlPool z = embedPool (Nat.le_succ k) z := by
          intro z; rw [embedPool_succ (Nat.le_refl k), embedPool_refl]
        rw [← hemb_eq x₀, ← hemb_eq y₀] at *
        rw [← hceq] at hrange
        exact hnode.back_law p0 A0 hc0 L v T x₀ y₀ hL hfixL hLt hvs hT0 hpre hx₀ hy₀
          hrange.1 hrange.2
    · have houtL : ¬ (CellLt (poolCell x) (poolCell (poolSlot t X v L)) ∧
          CellLt (poolCell y) (poolCell (poolSlot t X v L))) := by
        rw [hlt_x_iff, hlt_y_iff]; exact hrange
      have houtId : ¬ (CellLt (poolCell x) (poolCell (poolSlot t X v R.id)) ∧
          CellLt (poolCell y) (poolCell (poolSlot t X v R.id))) := by
        rw [hcXid']; exact hrange
      exact ⟨fun hp => False.elim (poolReadPos_outside _ x y T houtL hp),
        fun _ => poolReadNeg_outside _ x y T houtId⟩

/-! ### Top-Level `LabelSlotSystem`, Preorder, `Lemma 6.1` (`back:order`), and Filter 3 -/

/-- Full canonical label carrier at saturation parameter `s`. -/
abbrev Label (s : Nat) (R : RowSystem s) : Type :=
  Pool R.M (s * s)

/-- Top-level label legality at time `t` (`labels.tex` §6.1). -/
def IsLegalLabel {s : Nat} {R : RowSystem s} (bd : BaseData R) (t : Nat) (X : Label s R) : Prop :=
  LegalPool bd (s * s) t X

/-- Canonical `SlotSystem` of all legal enumerated labels (`labels.tex` §6.1 & `(5.4)`). -/
def LabelSlotSystem {s : Nat} {R : RowSystem s} (bd : BaseData R) : SlotSystem bd where
  Carrier := Label s R
  ValidAt := IsLegalLabel bd
  valid_time_bounds h := h.time_bounds
  slot t X v J := poolSlot t X v J
  slot_valid hX hJ hJt hvs := (hX.slot_legal hJ hJt hvs).1
  slot_id hX := hX.slot_id
  slot_comp hX hJ hK hJt hKv hws := hX.slot_comp hJ hK hJt hKv hws
  slot_fix hX hJ hfix hJt hvs := hX.slot_fix hJ hfix hJt hvs

/-- Bottom label constructor `β(n) : Label s R` (`labels.tex` line 27). -/
def betaLabel {s : Nat} {R : RowSystem s} (n : Nat) : Label s R :=
  betaPool (s * s) n

theorem betaLabel_legal {s : Nat} {R : RowSystem s} (bd : BaseData R) {t n : Nat}
    (hBt : bd.B bd.H < t) (hts : t < s) (hn : NumPresent bd n t) :
    IsLegalLabel bd t (betaLabel n) := by
  unfold IsLegalLabel betaLabel
  rw [← embedPool_beta (Nat.zero_le (s * s)) n]
  exact (LegalPool.embed_iff (Nat.zero_le (s * s)) t n).mpr ⟨hBt, hts, hn⟩

/-- Non-vacuity witness: `β(0)` is a legal enumerated label at `T 0` on every available column `T`. -/
theorem betaZero_legal_at_avail {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {T : Nat → Nat} (hT : Avail bd T) :
    IsLegalLabel bd (T 0) (betaLabel 0) :=
  betaLabel_legal bd hT.above_base
    (hT.isCol.entry_lt_sat (Nat.zero_le bd.H))
    (numPresent_zero bd hT.above_base)

/-- Rank-0 bit test `S_1(X)` (`labels.tex` line 28). -/
def bit1Test {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelSlotSystem bd) where
  rk := 0
  holds X _ := poolS1 X = true
  ext_eq _ h := h
  cov _ _ hX hJ hJT0 h := hX.s1_cov hJ hJT0 h
  up_zero _ {_ _ _} _ htw hws hX h := hX.s1_up htw hws h
  up_pos hrk := by omega

/-- Rank-0 bit test `S_2(X)` (`labels.tex` line 28). -/
def bit2Test {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelSlotSystem bd) where
  rk := 0
  holds X _ := poolS2 X = true
  ext_eq _ h := h
  cov _ _ hX hJ hJT0 h := hX.s2_cov hJ hJT0 h
  up_zero _ {_ _ _} _ htw hws hX h := hX.s2_up htw hws h
  up_pos hrk := by omega

/-- Cell eligibility `E_{Cell(X)}` pulled back to `LabelSlotSystem bd` (rank 6). -/
def labelCellEligTest {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelSlotSystem bd) :=
  (PrefixTest.cellEligTest bd).contramap
    poolCell
    (fun hX => hX.cell_valid)
    (fun hX hJ hJt hvs => (hX.slot_legal hJ hJt hvs).2)

/-- Low qualification test list `H_X = [K S_1(X), S_2(X)]` (`labels.tex` line 33). -/
def lowQualTests {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    List (PrefixTest (LabelSlotSystem bd)) :=
  [PrefixTest.reject (bit1Test bd), bit2Test bd]

/-- Full qualification test list `G_X = [K S_1(X), S_2(X), E_{Cell(X)}]` (`labels.tex` line 34). -/
def fullQualTests {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    List (PrefixTest (LabelSlotSystem bd)) :=
  [PrefixTest.reject (bit1Test bd), bit2Test bd, labelCellEligTest bd]

@[simp] theorem maxRank_lowQual {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest.maxRank (lowQualTests bd) = 1 := rfl

@[simp] theorem maxRank_fullQual {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest.maxRank (fullQualTests bd) = 6 := rfl

theorem bottom_fullQual {s : Nat} {R : RowSystem s} (bd : BaseData R)
    (n : Nat) (T : Nat → Nat) :
    ∀ G ∈ fullQualTests bd, G.holds (betaLabel (s := s) (R := R) n) T := by
  have hs1 : ∀ k, poolS1 (betaPool (M := R.M) k n) = false := by
    intro k; induction k with | zero => rfl | succ _ ih => exact ih
  have hs2 : ∀ k, poolS2 (betaPool (M := R.M) k n) = true := by
    intro k; induction k with | zero => rfl | succ _ ih => exact ih
  have hsl : ∀ k t v J, poolSlot t (betaPool (M := R.M) k n) v J = betaPool k n := by
    intro k; induction k with
    | zero => intros; rfl
    | succ _ ih => intros; dsimp [betaPool, poolSlot]; rw [ih]
  intro G hG
  rcases List.mem_cons.mp hG with rfl | h1
  · intro J _ _ hbad
    change poolS1 (poolSlot (T 0) (betaPool (s * s) n) (R.act J (T 0)) J) = true at hbad
    rw [hsl, hs1] at hbad
    cases hbad
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hs2 (s * s)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · change CellElig bd (poolCell (betaPool (s * s) n)) T
        rw [poolCell_beta]; trivial
      · cases h3

/-- Triple of labels `(X, (x, y))` for the ternary reading tests `R^±(X, x, y)`. -/
abbrev LabelTriple {s : Nat} {R : RowSystem s} (bd : BaseData R) : SlotSystem bd :=
  (LabelSlotSystem bd).prod ((LabelSlotSystem bd).prod (LabelSlotSystem bd))

/-- Rank-2 positive reading `R^+(X, x, y)` as a `PrefixTest` (`labels.tex` line 29). -/
def readPosTest {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelTriple bd) where
  rk := 2
  holds q T := poolReadPos q.1 q.2.1 q.2.2 T
  ext_eq heq h := poolReadPos_ext _ _ _ heq h
  cov _ hpre hq hJ hJT2 h :=
    (hq.1.read_cov hpre hq.2.1 hq.2.2 hJ hJT2).1 h
  up_zero hrk := by omega
  up_pos _ {_ _ _} _ hpre htw hws hq h :=
    (hq.1.read_up hpre htw hws).1 h

/-- Rank-2 negative reading `R^-(X, x, y)` as a `PrefixTest` (`labels.tex` line 29). -/
def readNegTest {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelTriple bd) where
  rk := 2
  holds q T := poolReadNeg q.1 q.2.1 q.2.2 T
  ext_eq heq h := poolReadNeg_ext _ _ _ heq h
  cov _ hpre hq hJ hJT2 h :=
    (hq.1.read_cov hpre hq.2.1 hq.2.2 hJ hJT2).2 h
  up_zero hrk := by omega
  up_pos _ {_ _ _} _ hpre htw hws hq h :=
    (hq.1.read_up hpre htw hws).2 h

/-- Top-level within-cell preorder `X ≼ Y` at time `t` (`labels.tex` lines 42–48). -/
def LabelLe {s : Nat} {R : RowSystem s} (bd : BaseData R) (t : Nat) (X Y : Label s R) : Prop :=
  poolPreorder bd (IsLegalLabel bd) t X Y

theorem LabelLe.refl {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat} {X : Label s R}
    (hX : IsLegalLabel bd t X) : LabelLe bd t X X := by
  dsimp [LabelLe, poolPreorder]
  refine ⟨rfl, ?_⟩
  cases hcell : poolCell X with
  | bot =>
    have hb := (hX.bot_isBeta hcell).2
    exact ⟨hb, hb, rfl⟩
  | pos _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨id, id⟩

theorem LabelLe.trans {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {X Y Z : Label s R} (hXY : LabelLe bd t X Y) (hYZ : LabelLe bd t Y Z) :
    LabelLe bd t X Z := by
  rcases hXY with ⟨hcXY, h1⟩
  rcases hYZ with ⟨hcYZ, h2⟩
  refine ⟨hcXY.trans hcYZ, ?_⟩
  cases hcell : poolCell X with
  | bot =>
    rw [hcell] at h1
    rw [← hcXY, hcell] at h2
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  | pos p A =>
    rw [hcell] at h1
    rw [← hcXY, hcell] at h2
    intro v J hJ hJt hvs T hT0 hpre x y hx hy hcx hcy
    have ⟨hp1, hn1⟩ := h1 v J hJ hJt hvs T hT0 hpre x y hx hy hcx hcy
    have ⟨hp2, hn2⟩ := h2 v J hJ hJt hvs T hT0 hpre x y hx hy hcx hcy
    exact ⟨fun h => hp2 (hp1 h), fun h => hn2 (hn1 h)⟩

/-- Preorder persistence under slot evaluation `(v, L)` (`labels.tex` lines 47–48):
    includes BOTH action `L X ≼ L Y` (`v = L t`) and extension `X|_v ≼ Y|_v` (`L = id`)! -/
theorem LabelLe.slot {s : Nat} {R : RowSystem s} {bd : BaseData R} {t v : Nat}
    {X Y : Label s R} {L : R.M}
    (hX : IsLegalLabel bd t X) (hY : IsLegalLabel bd t Y)
    (hXY : LabelLe bd t X Y) (hL : InAct bd L) (hLt : R.act L t ≤ v) (hvs : v < s) :
    LabelLe bd v (poolSlot t X v L) (poolSlot t Y v L) := by
  rcases hXY with ⟨hcXY, hbody⟩
  have ⟨hXv, hcXv⟩ := hX.slot_legal hL hLt hvs
  have ⟨hYv, hcYv⟩ := hY.slot_legal hL hLt hvs
  refine ⟨by rw [hcXv, hcYv, hcXY], ?_⟩
  cases hcell : poolCell X with
  | bot =>
    rw [hcell] at hbody hcXv
    rw [← hcXY, hcell] at hcYv
    have ⟨heqX, _⟩ := hX.bot_isBeta hcell
    have ⟨heqY, _⟩ := hY.bot_isBeta (hcXY.symm.trans hcell)
    have hXYeq : X = Y := by
      rw [heqX, heqY, hbody.2.2]
    subst hXYeq
    have hb := (hXv.bot_isBeta hcXv).2
    rw [hcXv]
    exact ⟨hb, hb, rfl⟩
  | pos p A =>
    rw [hcell] at hbody hcXv
    have hcValid : CellValid bd t (.pos p A) := by have := hX.cell_valid; rwa [hcell] at this
    rw [hcXv]
    cases hLc : actCell R L (.pos p A) with
    | bot => injection hLc
    | pos p' A' =>
      intro w J hJ hJv hws T hT0 hpre x y hx hy hcx hcy
      rw [hX.slot_comp hL hJ hLt hJv hws, hY.slot_comp hL hJ hLt hJv hws]
      have hts : t < s := hcValid.time_bounds.2
      have hJLv : R.act (R.comp J L) t ≤ w := by
        rw [R.act_comp J L t (by omega)]
        have hm := R.act_mono J hLt (by omega)
        omega
      have hJLc : actCell R (R.comp J L) (.pos p A) = actCell R J (.pos p' A') := by
        rw [actCell_comp hcValid J L, hLc]
      exact hbody w (R.comp J L) (hJ.comp hL) hJLv hws T hT0 hpre x y hx hy
        (by rwa [hJLc]) (by rwa [hJLc])

/-- Combined monotonicity of `R^+` and `R^-` in ALL THREE arguments `(X, x, y)`! -/
theorem read_mono_all {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {X₁ X₂ x₁ x₂ y₁ y₂ : Label s R} {T : Nat → Nat}
    (hpre : IsPrefix s 2 T)
    (hX₁ : IsLegalLabel bd (T 0) X₁) (_hX₂ : IsLegalLabel bd (T 0) X₂)
    (hx₁ : IsLegalLabel bd (T 0) x₁) (hx₂ : IsLegalLabel bd (T 0) x₂)
    (hy₁ : IsLegalLabel bd (T 0) y₁) (hy₂ : IsLegalLabel bd (T 0) y₂)
    (hleX : LabelLe bd (T 0) X₁ X₂)
    (hlex : LabelLe bd (T 0) x₁ x₂)
    (hley : LabelLe bd (T 0) y₁ y₂) :
    (poolReadPos X₁ x₁ y₁ T → poolReadPos X₂ x₂ y₂ T) ∧
    (poolReadNeg X₁ x₁ y₁ T → poolReadNeg X₂ x₂ y₂ T) := by
  have ⟨hinP, hinN⟩ := hX₁.read_mono_inputs hpre hx₁ hx₂ hy₁ hy₂ hlex hley
  have hts : T 0 < s := hX₁.time_bounds.2
  have hcX_eq : poolCell X₁ = poolCell X₂ := hleX.1
  by_cases hrange : CellLt (poolCell x₂) (poolCell X₁) ∧ CellLt (poolCell y₂) (poolCell X₁)
  · rcases hleX with ⟨_, hbody⟩
    cases hcell : poolCell X₁ with
    | bot => rw [hcell] at hrange; exact False.elim hrange.1
    | pos p A =>
      rw [hcell] at hbody hrange
      have hIdCell : actCell R R.id (.pos p A) = .pos p A := by
        apply actCell_id
        have := hX₁.cell_valid; rwa [hcell] at this
      have ⟨hXP, hXN⟩ := hbody (T 0) R.id (InAct.id bd)
        (by rw [R.act_id (T 0) (by omega)]; exact Nat.le_refl _) hts
        T rfl hpre x₂ y₂ hx₂ hy₂
        (by rw [hIdCell]; exact hrange.1) (by rw [hIdCell]; exact hrange.2)
      rw [hX₁.slot_id, _hX₂.slot_id] at hXP hXN
      exact ⟨fun h => hXP (hinP h), fun h => hXN (hinN h)⟩
  · have hrange₂ : ¬ (CellLt (poolCell x₂) (poolCell X₂) ∧ CellLt (poolCell y₂) (poolCell X₂)) := by
      rwa [← hcX_eq]
    exact ⟨fun h => False.elim (poolReadPos_outside X₁ x₂ y₂ T hrange (hinP h)),
      fun _ => poolReadNeg_outside X₂ x₂ y₂ T hrange₂⟩

/-- **`Lemma 6.1` (`back:order`, `labels.tex` lines 89–100)**:
    If `L ∈ Act` fixes `Cell(X)` and `L t < s`, then `L X ≼ X|_{L t}`. -/
theorem lemma61_back_order {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {t : Nat} {X : Label s R} {L : R.M}
    (hX : IsLegalLabel bd t X) (hL : InAct bd L)
    (hfixCell : actCell R L (poolCell X) = poolCell X)
    (hLt : R.act L t < s) :
    LabelLe bd (R.act L t) (poolSlot t X (R.act L t) L) (poolSlot t X (R.act L t) R.id) := by
  have hts : t < s := hX.time_bounds.2
  have hinfl : t ≤ R.act L t := R.act_infl L t (by omega)
  have ⟨hLX, hcLX⟩ := hX.slot_legal hL (Nat.le_refl _) hLt
  have ⟨_, hcXext⟩ := hX.slot_legal (InAct.id bd)
    (by rw [R.act_id t (by omega)]; exact hinfl) hLt
  refine ⟨by rw [hcLX, hcXext, hfixCell, actCell_id hX.cell_valid], ?_⟩
  cases hcell : poolCell X with
  | bot =>
    rw [hcell] at hcLX hcXext
    have ⟨heq, _⟩ := hX.bot_isBeta hcell
    have hsl : ∀ v J, poolSlot t (betaPool (M := R.M) (s * s) (poolBetaVal X)) v J =
        betaPool (s * s) (poolBetaVal X) :=
      fun v J => poolSlot_beta (s * s) t (poolBetaVal X) v J
    rw [hcLX]
    have heq_both : poolSlot t X (R.act L t) L = poolSlot t X (R.act L t) R.id := by
      conv => lhs; rw [heq]
      conv => rhs; rw [heq]
      rw [hsl, hsl]
    rw [← heq_both]
    have hb := (hLX.bot_isBeta hcLX).2
    exact ⟨hb, hb, rfl⟩
  | pos p A =>
    rw [hcell] at hfixCell hcLX
    have hcValid : CellValid bd t (.pos p A) := by have := hX.cell_valid; rwa [hcell] at this
    have hfixA0 : R.Fix L A.a0 :=
      R.fix_mono (Nat.le_succ _) (fix_ac_of_actCell_eq hcValid hfixCell)
    rw [hcLX, hfixCell]
    intro v J hJ hJLt hvs T hT0 hpre x y hx hy _ _
    have hJt_le_JLt : R.act J t ≤ R.act J (R.act L t) :=
      R.act_mono J hinfl (by omega)
    have hJt_s : R.act J t < s := by omega
    have hlhs : poolSlot (R.act L t) (poolSlot t X (R.act L t) L) v J =
        poolSlot (R.act J t) (poolSlot t X (R.act J t) J) v (R.bat J L) := by
      rw [hX.slot_comp hL hJ (Nat.le_refl _) hJLt hvs]
      rw [← R.bat_comp_self J L]
      exact (hX.slot_comp hJ (hJ.bat hL) (Nat.le_refl _)
        (by rw [R.act_bat_act J L (by omega)]; exact hJLt) hvs).symm
    have hrhs : poolSlot (R.act L t) (poolSlot t X (R.act L t) R.id) v J =
        poolSlot (R.act J t) (poolSlot t X (R.act J t) J) v R.id := by
      rw [hX.slot_comp (InAct.id bd) hJ
        (by rw [R.act_id t (by omega)]; exact hinfl) hJLt hvs]
      rw [R.comp_id]
      rw [hX.slot_comp hJ (InAct.id bd) (Nat.le_refl _)
        (by rw [R.act_id (R.act J t) (by omega)]; omega) hvs]
      rw [R.id_comp]
    rw [hlhs, hrhs]
    have ⟨hJX, hcJX⟩ := hX.slot_legal hJ (Nat.le_refl _) hJt_s
    rw [hcell] at hcJX
    have hfix_bat : R.Fix (R.bat J L) (A.act R J).a0 := by
      have ha0_s : A.a0 ≤ s := by dsimp [CellValid] at hcValid; omega
      exact R.fix_bat J L ha0_s hfixA0
    exact hJX.back_law hcJX (hJ.bat hL) hfix_bat
      (by rw [R.act_bat_act J L (by omega)]; exact hJLt) hvs hT0 hpre hx hy

/-! ### Top-Level Filter 3 Clashes Across All Legal Labels `X, x, y` -/

private theorem fullQual_to_poolFullQual {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {k : Nat} (hk : k ≤ s * s) {X : Pool R.M k} {T : Nat → Nat}
    (hG : ∀ G ∈ fullQualTests bd, G.holds (embedPool hk X) T) :
    poolFullQual bd X T := by
  have h1 := hG (PrefixTest.reject (bit1Test bd)) (by simp [fullQualTests])
  have h2 := hG (bit2Test bd) (by simp [fullQualTests])
  have h3 := hG (labelCellEligTest bd) (by simp [fullQualTests])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro J hJ hJT1 hs1
    apply h1 J hJ hJT1
    change poolS1 (poolSlot (T 0) (embedPool hk X) (R.act J (T 0)) J) = true
    rw [poolSlot_embed hk, poolS1_embed hk]
    exact hs1
  · change poolS2 (embedPool hk X) = true at h2
    rwa [poolS2_embed hk] at h2
  · change CellElig bd (poolCell (embedPool hk X)) T at h3
    rwa [poolCell_embed hk] at h3

/-- Top-level Filter 3a (`labels.tex` lines 76–78):
    On any available column `T`, `KR^+(X, x, y; T)` and `KR^-(X, x, y; T)` cannot both hold
    for fully qualified legal `X, x, y` (valid both inside AND outside `x, y < Cell(X)`). -/
theorem label_reject_clash {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {T : Nat → Nat} (hT : Avail bd T)
    {X x y : Label s R}
    (hX : IsLegalLabel bd (T 0) X) (hx : IsLegalLabel bd (T 0) x) (hy : IsLegalLabel bd (T 0) y)
    (hGX : ∀ G ∈ fullQualTests bd, G.holds X T)
    (hGx : ∀ G ∈ fullQualTests bd, G.holds x T)
    (hGy : ∀ G ∈ fullQualTests bd, G.holds y T)
    (hKRp : (PrefixTest.reject (readPosTest bd)).holds (X, (x, y)) T)
    (hKRn : (PrefixTest.reject (readNegTest bd)).holds (X, (x, y)) T) : False := by
  have hpre3 : IsPrefix s 3 T := hT.isCol.take (by have := bd.hH; omega)
  by_cases hrange : CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X)
  · suffices haux : ∀ (m : Nat) (hm : m ≤ s * s) (Xm : Pool R.M m),
        X = embedPool hm Xm → LegalPool bd m (T 0) Xm → False by
      exact haux (s * s) (Nat.le_refl _) X (embedPool_refl _ X).symm hX
    intro m
    induction m with
    | zero =>
      intro hm Xm hXeq _
      rw [hXeq, poolCell_embed hm Xm] at hrange
      exact False.elim hrange.1
    | succ k ih =>
      intro hm Xm hXeq hXm
      have hk : k ≤ s * s := by omega
      cases Xm with
      | inl Y =>
        change X = embedPool hm (inlPool Y) at hXeq
        have hemb : embedPool hm (inlPool Y) = embedPool hk Y := by
          rw [inlPool_eq_embedSucc Y, embedPool_trans (Nat.le_succ k) hm]
        exact ih hk Y (hXeq.trans hemb) hXm
      | inr node =>
        change X = embedPool hm (inrPool node) at hXeq
        rcases hXm with ⟨ht_eq, hnode⟩
        obtain ⟨p, A, hcell, hc, hpos⟩ := hnode.cell_pos
        rw [ht_eq] at hpos
        have hc' : CellValid bd (T 0) (.pos p A) := by rwa [← ht_eq]
        have hr1 : CellLt (poolCell x) (.pos p A) := by
          have h := hrange.1; rw [hXeq, poolCell_embed hm (inrPool node)] at h
          dsimp [poolCell, inrPool] at h; rwa [hcell] at h
        have hr2 : CellLt (poolCell y) (.pos p A) := by
          have h := hrange.2; rw [hXeq, poolCell_embed hm (inrPool node)] at h
          dsimp [poolCell, inrPool] at h; rwa [hcell] at h
        have hx_st : match poolCell x with | .bot => True | .pos _ Ax => posStage s (T 0) Ax < k := by
          cases hcx : poolCell x with
          | bot => trivial
          | pos px Ax =>
            have hxv : CellValid bd (T 0) (.pos px Ax) := by have := hx.cell_valid; rwa [hcx] at this
            rw [hcx] at hr1; have := posStage_lt_of_cellLt hxv hc' hr1; omega
        have hy_st : match poolCell y with | .bot => True | .pos _ Ay => posStage s (T 0) Ay < k := by
          cases hcy : poolCell y with
          | bot => trivial
          | pos py Ay =>
            have hyv : CellValid bd (T 0) (.pos py Ay) := by have := hy.cell_valid; rwa [hcy] at this
            rw [hcy] at hr2; have := posStage_lt_of_cellLt hyv hc' hr2; omega
        obtain ⟨x₀, hx_eq, hx₀⟩ := hx.exists_lower hk hx_st
        obtain ⟨y₀, hy_eq, hy₀⟩ := hy.exists_lower hk hy_st
        have hGX0 : poolFullQual bd (inrPool node) T :=
          fullQual_to_poolFullQual hm (by rwa [← hXeq])
        have hGx0 : poolFullQual bd x₀ T :=
          fullQual_to_poolFullQual hk (by rwa [← hx_eq])
        have hGy0 : poolFullQual bd y₀ T :=
          fullQual_to_poolFullQual hk (by rwa [← hy_eq])
        have hx_emb1 : x = embedPool hm (inlPool x₀) := by
          rw [inlPool_eq_embedSucc x₀, embedPool_trans (Nat.le_succ k) hm, hx_eq]
        have hy_emb1 : y = embedPool hm (inlPool y₀) := by
          rw [inlPool_eq_embedSucc y₀, embedPool_trans (Nat.le_succ k) hm, hy_eq]
        have hRp0 : poolRejectPos bd (inrPool node) (inlPool x₀) (inlPool y₀) T := by
          intro J hJ hJT3 hp
          apply hKRp J hJ hJT3
          change poolReadPos (poolSlot (T 0) X (R.act J (T 0)) J)
            (poolSlot (T 0) x (R.act J (T 0)) J) (poolSlot (T 0) y (R.act J (T 0)) J) (actSeq R J T)
          rw [hXeq, hx_emb1, hy_emb1, poolSlot_embed hm, poolSlot_embed hm, poolSlot_embed hm]
          exact (poolReadPos_embed hm _ _ _ _).mpr hp
        have hRn0 : poolRejectNeg bd (inrPool node) (inlPool x₀) (inlPool y₀) T := by
          intro J hJ hJT3 hn
          apply hKRn J hJ hJT3
          change poolReadNeg (poolSlot (T 0) X (R.act J (T 0)) J)
            (poolSlot (T 0) x (R.act J (T 0)) J) (poolSlot (T 0) y (R.act J (T 0)) J) (actSeq R J T)
          rw [hXeq, hx_emb1, hy_emb1, poolSlot_embed hm, poolSlot_embed hm, poolSlot_embed hm]
          exact (poolReadNeg_embed hm _ _ _ _).mpr hn
        have hcx₀ : CellLt (poolCell x₀) node.cell := by
          rw [hx_eq, poolCell_embed hk, ← hcell] at hr1; exact hr1
        have hcy₀ : CellLt (poolCell y₀) node.cell := by
          rw [hy_eq, poolCell_embed hk, ← hcell] at hr2; exact hr2
        exact hnode.filter_reject_clash T x₀ y₀ hT ht_eq.symm
          (by rwa [ht_eq]) (by rwa [ht_eq]) hcx₀ hcy₀ hGX0 hGx0 hGy0 hRp0 hRn0
  · exact PrefixTest.reject_close_immediate (readNegTest bd) hpre3
      (p := (X, (x, y))) ⟨hX, hx, hy⟩ hKRn
      (poolReadNeg_outside X x y T hrange)

/-- Top-level Filter 3b (`labels.tex` lines 78–80):
    On any available edge `T → V`, `R^+(X, x, y; T)` and `R^-(X, x, y; T)` cannot both hold
    for fully qualified legal `X, x, y`. -/
theorem label_reading_clash {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {T V : Nat → Nat} (hT : Avail bd T) (hTV : Edge R bd.H T V)
    {X x y : Label s R}
    (hX : IsLegalLabel bd (T 0) X) (hx : IsLegalLabel bd (T 0) x) (hy : IsLegalLabel bd (T 0) y)
    (hGX : ∀ G ∈ fullQualTests bd, G.holds X T)
    (hGx : ∀ G ∈ fullQualTests bd, G.holds x T)
    (hGy : ∀ G ∈ fullQualTests bd, G.holds y T)
    (hRp : (readPosTest bd).holds (X, (x, y)) T)
    (hRn : (readNegTest bd).holds (X, (x, y)) T) : False := by
  by_cases hrange : CellLt (poolCell x) (poolCell X) ∧ CellLt (poolCell y) (poolCell X)
  · suffices haux : ∀ (m : Nat) (hm : m ≤ s * s) (Xm : Pool R.M m),
        X = embedPool hm Xm → LegalPool bd m (T 0) Xm → False by
      exact haux (s * s) (Nat.le_refl _) X (embedPool_refl _ X).symm hX
    intro m
    induction m with
    | zero =>
      intro hm Xm hXeq _
      rw [hXeq, poolCell_embed hm Xm] at hrange
      exact False.elim hrange.1
    | succ k ih =>
      intro hm Xm hXeq hXm
      have hk : k ≤ s * s := by omega
      cases Xm with
      | inl Y =>
        change X = embedPool hm (inlPool Y) at hXeq
        have hemb : embedPool hm (inlPool Y) = embedPool hk Y := by
          rw [inlPool_eq_embedSucc Y, embedPool_trans (Nat.le_succ k) hm]
        exact ih hk Y (hXeq.trans hemb) hXm
      | inr node =>
        change X = embedPool hm (inrPool node) at hXeq
        rcases hXm with ⟨ht_eq, hnode⟩
        obtain ⟨p, A, hcell, hc, hpos⟩ := hnode.cell_pos
        rw [ht_eq] at hpos
        have hc' : CellValid bd (T 0) (.pos p A) := by rwa [← ht_eq]
        have hr1 : CellLt (poolCell x) (.pos p A) := by
          have h := hrange.1; rw [hXeq, poolCell_embed hm (inrPool node)] at h
          dsimp [poolCell, inrPool] at h; rwa [hcell] at h
        have hr2 : CellLt (poolCell y) (.pos p A) := by
          have h := hrange.2; rw [hXeq, poolCell_embed hm (inrPool node)] at h
          dsimp [poolCell, inrPool] at h; rwa [hcell] at h
        have hx_st : match poolCell x with | .bot => True | .pos _ Ax => posStage s (T 0) Ax < k := by
          cases hcx : poolCell x with
          | bot => trivial
          | pos px Ax =>
            have hxv : CellValid bd (T 0) (.pos px Ax) := by have := hx.cell_valid; rwa [hcx] at this
            rw [hcx] at hr1; have := posStage_lt_of_cellLt hxv hc' hr1; omega
        have hy_st : match poolCell y with | .bot => True | .pos _ Ay => posStage s (T 0) Ay < k := by
          cases hcy : poolCell y with
          | bot => trivial
          | pos py Ay =>
            have hyv : CellValid bd (T 0) (.pos py Ay) := by have := hy.cell_valid; rwa [hcy] at this
            rw [hcy] at hr2; have := posStage_lt_of_cellLt hyv hc' hr2; omega
        obtain ⟨x₀, hx_eq, hx₀⟩ := hx.exists_lower hk hx_st
        obtain ⟨y₀, hy_eq, hy₀⟩ := hy.exists_lower hk hy_st
        have hGX0 : poolFullQual bd (inrPool node) T :=
          fullQual_to_poolFullQual hm (by rwa [← hXeq])
        have hGx0 : poolFullQual bd x₀ T :=
          fullQual_to_poolFullQual hk (by rwa [← hx_eq])
        have hGy0 : poolFullQual bd y₀ T :=
          fullQual_to_poolFullQual hk (by rwa [← hy_eq])
        have hx_emb1 : x = embedPool hm (inlPool x₀) := by
          rw [inlPool_eq_embedSucc x₀, embedPool_trans (Nat.le_succ k) hm, hx_eq]
        have hy_emb1 : y = embedPool hm (inlPool y₀) := by
          rw [inlPool_eq_embedSucc y₀, embedPool_trans (Nat.le_succ k) hm, hy_eq]
        have hcx₀ : CellLt (poolCell x₀) node.cell := by
          rw [hx_eq, poolCell_embed hk, ← hcell] at hr1; exact hr1
        have hcy₀ : CellLt (poolCell y₀) node.cell := by
          rw [hy_eq, poolCell_embed hk, ← hcell] at hr2; exact hr2
        have hp_raw : poolReadPos (inrPool node) (inlPool x₀) (inlPool y₀) T := by
          change poolReadPos X x y T at hRp
          rw [hXeq, hx_emb1, hy_emb1] at hRp
          exact (poolReadPos_embed hm _ _ _ _).mp hRp
        have hn_raw : poolReadNeg (inrPool node) (inlPool x₀) (inlPool y₀) T := by
          change poolReadNeg X x y T at hRn
          rw [hXeq, hx_emb1, hy_emb1] at hRn
          exact (poolReadNeg_embed hm _ _ _ _).mp hRn
        dsimp [poolReadPos, projOne, inrPool, inlPool] at hp_raw
        dsimp [poolReadNeg, projOne, inrPool, inlPool] at hn_raw
        exact hnode.filter_reading_clash T V x₀ y₀ hT hTV ht_eq.symm
          (by rwa [ht_eq]) (by rwa [ht_eq]) hcx₀ hcy₀ hGX0 hGx0 hGy0
          hp_raw.2.2 (hn_raw ⟨hcx₀, hcy₀⟩)
  · exact poolReadPos_outside X x y T hrange hRp

/-! ### §6.2 Auxiliary Formula Language, Dual Signs `(6.2)`, and `Lemma 6.2` (`4m + 5` Bound) -/

/-- Unbound multi-premise command `[Δ](p; T)` (`labels.tex` lines 125, 170),
    implemented via `mkCommand P (SlotSystem.unit bd)`. -/
def mkUnboundCmd {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (Δ : List (PrefixTest P)) : PrefixTest P :=
  PrefixTest.mkCommand P (SlotSystem.unit bd) (Δ.map PrefixTest.wkUnit)

@[simp] theorem maxRank_map_wkUnit {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (Δ : List (PrefixTest P)) :
    PrefixTest.maxRank (Δ.map PrefixTest.wkUnit) = PrefixTest.maxRank Δ := by
  induction Δ with
  | nil => rfl
  | cons A rest ih =>
    simp [List.map, PrefixTest.maxRank, PrefixTest.wkUnit, PrefixTest.wk, PrefixTest.contramap, ih]

@[simp] theorem mkUnboundCmd_rk {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (Δ : List (PrefixTest P)) :
    (mkUnboundCmd Δ).rk = 1 + PrefixTest.maxRank Δ := by
  dsimp [mkUnboundCmd, PrefixTest.mkCommand]
  rw [maxRank_map_wkUnit]

theorem unbound_close_immediate {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (Δ : List (PrefixTest P))
    {T : Nat → Nat} (hT : IsPrefix s (1 + PrefixTest.maxRank Δ) T)
    {p : P.Carrier} (hp : P.ValidAt (T 0) p)
    (hcmd : (mkUnboundCmd Δ).holds p T)
    (hinst : ∀ A ∈ Δ, A.holds p T) : False := by
  have hT' : IsPrefix s (1 + PrefixTest.maxRank (Δ.map PrefixTest.wkUnit)) T := by
    rwa [maxRank_map_wkUnit]
  apply PrefixTest.cmd_close_immediate (Δ.map PrefixTest.wkUnit) hT' hp
    (z := ()) (P.valid_time_bounds hp) hcmd
  intro B hB
  rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
  exact hinst A hA

/-- Unbound compression specialization of `Lemma 5.3`:
    if `Γ ++ Δ` closes in `m` edges, then `Γ ⇒_fin [Δ]` in `m + 1` edges. -/
theorem unbound_compression {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (ctx : PrefixTest.ChainContext P)
    (Γ Δ : List (PrefixTest P)) (m : Nat)
    (hH_Γ : ∀ G ∈ Γ, G.rk ≤ bd.H)
    (hH_cmd : 1 + PrefixTest.maxRank Δ ≤ bd.H)
    (hclose : ∀ (ch : AvailChain bd m) (p : P.Carrier),
      P.ValidAt (ch.col 0 0) p → ctx.Ok ch p →
      (∀ G ∈ Γ, G.holds p (ch.col 0)) →
      (∀ A ∈ Δ, A.holds p (ch.col 0)) → False) :
    PrefixTest.FinConseq ctx Γ (mkUnboundCmd Δ) (m + 1) := by
  apply PrefixTest.lemma53_compression ctx Γ (Δ.map PrefixTest.wkUnit) m hH_Γ
    (by rwa [maxRank_map_wkUnit])
  intro ch p _ hp _ hctx hΓ hΔ
  apply hclose ch p hp hctx hΓ
  intro A hA
  exact hΔ A.wkUnit (List.mem_map_of_mem hA)

/-- Parameter system equipped with a covariant preorder and full-qualification test list. -/
structure PreorderedParams {s : Nat} {R : RowSystem s} (bd : BaseData R) where
  sys : SlotSystem bd
  le : Nat → sys.Carrier → sys.Carrier → Prop
  le_refl : ∀ {t p}, sys.ValidAt t p → le t p p
  le_trans : ∀ {t p₁ p₂ p₃}, le t p₁ p₂ → le t p₂ p₃ → le t p₁ p₃
  le_slot : ∀ {t v p₁ p₂ L},
    sys.ValidAt t p₁ → sys.ValidAt t p₂ → le t p₁ p₂ →
    InAct bd L → R.act L t ≤ v → v < s →
    le v (sys.slot t p₁ v L) (sys.slot t p₂ v L)
  qual : List (PrefixTest sys)
  qual_rk : ∀ G ∈ qual, G.rk ≤ 6

namespace PreorderedParams

variable {s : Nat} {R : RowSystem s} {bd : BaseData R}

@[reducible] def unit (bd : BaseData R) : PreorderedParams bd where
  sys := SlotSystem.unit bd
  le _ _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  le_slot _ _ _ _ _ _ := trivial
  qual := []
  qual_rk _ h := by cases h

@[reducible] def labels (bd : BaseData R) : PreorderedParams bd where
  sys := LabelSlotSystem bd
  le := LabelLe bd
  le_refl h := LabelLe.refl h
  le_trans h1 h2 := LabelLe.trans h1 h2
  le_slot h1 h2 hle hL hLt hvs := LabelLe.slot h1 h2 hle hL hLt hvs
  qual := fullQualTests bd
  qual_rk G hG := by
    have := PrefixTest.mem_rk_le_maxRank hG
    rw [maxRank_fullQual] at this
    exact this

@[reducible] def cells (bd : BaseData R) : PreorderedParams bd where
  sys := SlotSystem.cells bd
  le _ c₁ c₂ := c₁ = c₂
  le_refl _ := rfl
  le_trans h1 h2 := h1.trans h2
  le_slot _ _ hle _ _ _ := by rw [hle]
  qual := [PrefixTest.cellEligTest bd]
  qual_rk G hG := by
    simp only [List.mem_singleton] at hG; rw [hG]; exact Nat.le_refl 6

@[reducible] def numbers (bd : BaseData R) : PreorderedParams bd where
  sys := SlotSystem.numbers bd
  le _ n₁ n₂ := n₁ = n₂
  le_refl _ := rfl
  le_trans h1 h2 := h1.trans h2
  le_slot _ _ hle _ _ _ := hle
  qual := []
  qual_rk _ h := by cases h

@[reducible] def prod (P₁ P₂ : PreorderedParams bd) : PreorderedParams bd where
  sys := P₁.sys.prod P₂.sys
  le t x y := P₁.le t x.1 y.1 ∧ P₂.le t x.2 y.2
  le_refl h := ⟨P₁.le_refl h.1, P₂.le_refl h.2⟩
  le_trans h1 h2 := ⟨P₁.le_trans h1.1 h2.1, P₂.le_trans h1.2 h2.2⟩
  le_slot h1 h2 hle hL hLt hvs :=
    ⟨P₁.le_slot h1.1 h2.1 hle.1 hL hLt hvs, P₂.le_slot h1.2 h2.2 hle.2 hL hLt hvs⟩
  qual := P₁.qual.map PrefixTest.wk ++ P₂.qual.map PrefixTest.snd
  qual_rk G hG := by
    rcases List.mem_append.mp hG with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩
      exact P₁.qual_rk A hA
    · rcases List.mem_map.mp h2 with ⟨A, hA, rfl⟩
      exact P₂.qual_rk A hA

end PreorderedParams

/-- Monotone slot-preserving label projection from `P` into `LabelSlotSystem bd`
    whose target label is guaranteed qualified by `P.qual`. -/
structure QualifiedLabelTerm {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) where
  eval : P.sys.Carrier → Label s R
  valid : ∀ {t p}, P.sys.ValidAt t p → IsLegalLabel bd t (eval p)
  slot_comm : ∀ {t p v J}, P.sys.ValidAt t p → InAct bd J → R.act J t ≤ v → v < s →
    eval (P.sys.slot t p v J) = poolSlot t (eval p) v J
  mono : ∀ {t p₁ p₂}, P.sys.ValidAt t p₁ → P.sys.ValidAt t p₂ →
    P.le t p₁ p₂ → LabelLe bd t (eval p₁) (eval p₂)
  qualified : ∀ {p T}, (∀ Q ∈ P.qual, Q.holds p T) →
    ∀ G ∈ fullQualTests bd, G.holds (eval p) T

/-- Rank-0 invariant atomic predicate (`labels.tex` lines 104–115):
    cell equality/order, `⊥`, numerical relations/graphs on bottom labels, and `B_δ`. -/
structure InvariantAtom {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) where
  pred : P.sys.Carrier → Prop
  slot_inv : ∀ {t p v J}, P.sys.ValidAt t p → InAct bd J → R.act J t ≤ v → v < s →
    (pred (P.sys.slot t p v J) ↔ pred p)
  le_inv : ∀ {t p₁ p₂}, P.sys.ValidAt t p₁ → P.sys.ValidAt t p₂ →
    P.le t p₁ p₂ → (pred p₁ ↔ pred p₂)

def InvariantAtom.posTest {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (at0 : InvariantAtom P) : PrefixTest P.sys where
  rk := 0
  holds p _ := at0.pred p
  ext_eq _ h := h
  cov _ _ hp hJ hJT0 h := (at0.slot_inv hp hJ (Nat.le_refl _) hJT0).mpr h
  up_zero _ {_ T _} _ htw hws hp h :=
    (at0.slot_inv hp (InAct.id bd)
      (by have := (P.sys.valid_time_bounds hp).2; rw [R.act_id (T 0) (by omega)]; exact htw)
      hws).mpr h
  up_pos hrk := by omega

def InvariantAtom.negTest {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (at0 : InvariantAtom P) : PrefixTest P.sys where
  rk := 0
  holds p _ := ¬ at0.pred p
  ext_eq _ h := h
  cov _ _ hp hJ hJT0 h hbad := h ((at0.slot_inv hp hJ (Nat.le_refl _) hJT0).mp hbad)
  up_zero _ {_ T _} _ htw hws hp h hbad :=
    h ((at0.slot_inv hp (InAct.id bd)
      (by have := (P.sys.valid_time_bounds hp).2; rw [R.act_id (T 0) (by omega)]; exact htw)
      hws).mp hbad)
  up_pos hrk := by omega

/-- Auxiliary formula language of §6.2 (`labels.tex` lines 104–129). -/
inductive Formula {s : Nat} {R : RowSystem s} {bd : BaseData R} :
    PreorderedParams bd → Type 1 where
  | atomR {P : PreorderedParams bd}
      (fZ fx fy : QualifiedLabelTerm P) : Formula P
  | atom0 {P : PreorderedParams bd}
      (at0 : InvariantAtom P) : Formula P
  | neg {P : PreorderedParams bd}
      (φ : Formula P) : Formula P
  | conj {P : PreorderedParams bd}
      (φ₁ φ₂ : Formula P) : Formula P
  | exLabel {P : PreorderedParams bd}
      (φ : Formula (P.prod (PreorderedParams.labels bd))) : Formula P
  | exCell {P : PreorderedParams bd}
      (φ : Formula (P.prod (PreorderedParams.cells bd))) : Formula P
  | exNum {P : PreorderedParams bd}
      (φ : Formula (P.prod (PreorderedParams.numbers bd))) : Formula P

/-- Logical connective/quantifier depth `e` (`labels.tex` lines 139, 145:
    negation makes no change to the complementarity bound). -/
def Formula.depth {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} : Formula P → Nat
  | .atomR _ _ _ => 0
  | .atom0 _ => 0
  | .neg φ => φ.depth
  | .conj φ₁ φ₂ => Nat.max φ₁.depth φ₂.depth + 1
  | .exLabel φ => φ.depth + 1
  | .exCell φ => φ.depth + 1
  | .exNum φ => φ.depth + 1

/-- Pull back a ternary label reading test along `(fZ, fx, fy)`. -/
def pullReading {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (A : PrefixTest (LabelTriple bd))
    (fZ fx fy : QualifiedLabelTerm P) : PrefixTest P.sys :=
  A.contramap
    (fun p => (fZ.eval p, (fx.eval p, fy.eval p)))
    (fun hp => ⟨fZ.valid hp, fx.valid hp, fy.valid hp⟩)
    (fun hp hJ hJt hvs =>
      Prod.ext (fZ.slot_comm hp hJ hJt hvs)
        (Prod.ext (fx.slot_comm hp hJ hJt hvs) (fy.slot_comm hp hJ hJt hvs)))

/-- Dual formula signs `(D^+_φ, D^-_φ)` (`labels.tex` eq. (6.2) `\eqref{signs}`). -/
def Formula.signs {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} : Formula P → PrefixTest P.sys × PrefixTest P.sys
  | .atomR fZ fx fy =>
      (pullReading (readPosTest bd) fZ fx fy, pullReading (readNegTest bd) fZ fx fy)
  | .atom0 at0 =>
      (at0.posTest, at0.negTest)
  | .neg φ =>
      (φ.signs.2, φ.signs.1)
  | .conj φ₁ φ₂ =>
      (PrefixTest.reject (mkUnboundCmd [φ₁.signs.1, φ₂.signs.1]),
       mkUnboundCmd [PrefixTest.reject φ₁.signs.2, PrefixTest.reject φ₂.signs.2])
  | .exLabel φ =>
      let Gz : List (PrefixTest (P.sys.prod (LabelSlotSystem bd))) :=
        (fullQualTests bd).map (PrefixTest.snd (P := P.sys))
      (PrefixTest.reject (PrefixTest.mkCommand P.sys (LabelSlotSystem bd) (Gz ++ [φ.signs.1])),
       PrefixTest.mkCommand P.sys (LabelSlotSystem bd) (Gz ++ [PrefixTest.reject φ.signs.2]))
  | .exCell φ =>
      let Gz : List (PrefixTest (P.sys.prod (SlotSystem.cells bd))) :=
        [(PrefixTest.cellEligTest bd).snd (P := P.sys)]
      (PrefixTest.reject (PrefixTest.mkCommand P.sys (SlotSystem.cells bd) (Gz ++ [φ.signs.1])),
       PrefixTest.mkCommand P.sys (SlotSystem.cells bd) (Gz ++ [PrefixTest.reject φ.signs.2]))
  | .exNum φ =>
      (PrefixTest.reject (PrefixTest.mkCommand P.sys (SlotSystem.numbers bd) [φ.signs.1]),
       PrefixTest.mkCommand P.sys (SlotSystem.numbers bd) [PrefixTest.reject φ.signs.2])

def Formula.D_pos {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula P) : PrefixTest P.sys :=
  φ.signs.1

def Formula.D_neg {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula P) : PrefixTest P.sys :=
  φ.signs.2

/-! ### Monotonicity of `D^+_φ` and `D^-_φ` in Free Parameters (`labels.tex` lines 129–133) -/

/-- Test monotonicity with respect to `P.le` at valid prefixes `IsPrefix s A.rk T`. -/
def IsParamMono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (A : PrefixTest P.sys) : Prop :=
  ∀ {T : Nat → Nat} {p₁ p₂ : P.sys.Carrier},
    IsPrefix s A.rk T →
    P.sys.ValidAt (T 0) p₁ → P.sys.ValidAt (T 0) p₂ →
    P.le (T 0) p₁ p₂ →
    A.holds p₁ T → A.holds p₂ T

/-- First reversal: if `A` is increasing in `p`, `K A` is decreasing in `p`. -/
theorem reject_anti_of_mono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {A : PrefixTest P.sys} (hmono : IsParamMono A) :
    ∀ {T : Nat → Nat} {p₁ p₂ : P.sys.Carrier},
      IsPrefix s (1 + A.rk) T →
      P.sys.ValidAt (T 0) p₁ → P.sys.ValidAt (T 0) p₂ →
      P.le (T 0) p₁ p₂ →
      (PrefixTest.reject A).holds p₂ T → (PrefixTest.reject A).holds p₁ T := by
  intro T p₁ p₂ hpre hp₁ hp₂ hle hrej J hJ hJT ha₁
  have hT_A : IsPrefix s A.rk T := hpre.take (by omega)
  have hJA_sat : R.act J (T A.rk) < s := by
    have hm := R.act_mono J (hpre.entry_le_entry (i := A.rk) (j := 1 + A.rk) (by omega) (Nat.le_refl _))
      (by have := hpre.2; omega)
    omega
  have hJT0_sat : R.act J (T 0) < s := by
    have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
      (by have := hpre.2; omega)
    omega
  have hJT_pre : IsPrefix s A.rk (actSeq R J T) := hT_A.act R J hJA_sat
  have hJp₁ : P.sys.ValidAt (R.act J (T 0)) (P.sys.actParam (T 0) p₁ J) :=
    P.sys.actParam_valid hp₁ hJ hJT0_sat
  have hJp₂ : P.sys.ValidAt (R.act J (T 0)) (P.sys.actParam (T 0) p₂ J) :=
    P.sys.actParam_valid hp₂ hJ hJT0_sat
  have hJle : P.le (R.act J (T 0)) (P.sys.actParam (T 0) p₁ J) (P.sys.actParam (T 0) p₂ J) :=
    P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
  exact hrej J hJ hJT (hmono hJT_pre hJp₁ hJp₂ hJle ha₁)

/-- Two-reversal monotonicity for the 1-constituent `(6.2)` schema (`ex*` and guarded signs `B^±`). -/
theorem schema_one_signs_mono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P Z : PreorderedParams bd}
    (Gz : List (PrefixTest (P.sys.prod Z.sys)))
    (hGz_indep : ∀ (T : Nat → Nat) (p₁ p₂ : P.sys.Carrier) (z : Z.sys.Carrier),
      P.le (T 0) p₁ p₂ →
      ((∀ G ∈ Gz, G.holds (p₁, z) T) ↔ (∀ G ∈ Gz, G.holds (p₂, z) T)))
    (a a' : PrefixTest (P.sys.prod Z.sys))
    (ha : IsParamMono (P := P.prod Z) a)
    (ha' : IsParamMono (P := P.prod Z) a') :
    IsParamMono (P := P) (PrefixTest.reject (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [a]))) ∧
    IsParamMono (P := P) (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [PrefixTest.reject a'])) := by
  have hCpos_anti : ∀ {T : Nat → Nat} {p₁ p₂ : P.sys.Carrier},
      IsPrefix s (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [a])).rk T →
      P.sys.ValidAt (T 0) p₁ → P.sys.ValidAt (T 0) p₂ →
      P.le (T 0) p₁ p₂ →
      (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [a])).holds p₂ T →
      (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [a])).holds p₁ T := by
    intro T p₁ p₂ hpre hp₁ hp₂ hle h₂ J hJ hJT ⟨z, hz, hall⟩
    have hJT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT
    have hJp1 : P.sys.ValidAt (actSeq R J T 0) (P.sys.actParam (T 0) p₁ J) :=
      P.sys.actParam_valid hp₁ hJ hJT0_sat
    have hJp2 : P.sys.ValidAt (actSeq R J T 0) (P.sys.actParam (T 0) p₂ J) :=
      P.sys.actParam_valid hp₂ hJ hJT0_sat
    have hJle : P.le (actSeq R J T 0) (P.sys.actParam (T 0) p₁ J) (P.sys.actParam (T 0) p₂ J) :=
      P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
    have hark : a.rk ≤ (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [a])).rk := by
      have := PrefixTest.mem_rk_le_maxRank (A := a) (Δ := Gz ++ [a]) (by simp)
      dsimp [PrefixTest.mkCommand]; omega
    have hJT_a : IsPrefix s a.rk (actSeq R J T) := (hpre.act R J hJT).take hark
    apply h₂ J hJ hJT
    refine ⟨z, hz, ?_⟩
    have hGz1 : ∀ G ∈ Gz, G.holds (P.sys.actParam (T 0) p₁ J, z) (actSeq R J T) :=
      fun G hG => hall G (List.mem_append_left _ hG)
    have hGz2 := (hGz_indep (actSeq R J T) _ _ z hJle).mp hGz1
    intro B hB
    rcases List.mem_append.mp hB with hG | hA
    · exact hGz2 B hG
    · simp only [List.mem_singleton] at hA
      rw [hA]
      exact ha hJT_a (p₁ := (P.sys.actParam (T 0) p₁ J, z)) (p₂ := (P.sys.actParam (T 0) p₂ J, z))
        ⟨hJp1, hz⟩ ⟨hJp2, hz⟩ ⟨hJle, Z.le_refl hz⟩
        (hall a (List.mem_append_right _ (by simp)))
  refine ⟨?_, ?_⟩
  · intro T p₁ p₂ hpre hp₁ hp₂ hle h₁ J hJ hJT hc₂
    have hJT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT
    have hJp1 := P.sys.actParam_valid hp₁ hJ hJT0_sat
    have hJp2 := P.sys.actParam_valid hp₂ hJ hJT0_sat
    have hJle := P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
    have hJT_c : IsPrefix s (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [a])).rk (actSeq R J T) :=
      (hpre.act R J hJT).take (by dsimp [PrefixTest.reject]; omega)
    exact h₁ J hJ hJT (hCpos_anti hJT_c hJp1 hJp2 hJle hc₂)
  · intro T p₁ p₂ hpre hp₁ hp₂ hle h₁ J hJ hJT ⟨z, hz, hall⟩
    have hJT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT
    have hJp1 : P.sys.ValidAt (actSeq R J T 0) (P.sys.actParam (T 0) p₁ J) :=
      P.sys.actParam_valid hp₁ hJ hJT0_sat
    have hJp2 : P.sys.ValidAt (actSeq R J T 0) (P.sys.actParam (T 0) p₂ J) :=
      P.sys.actParam_valid hp₂ hJ hJT0_sat
    have hJle : P.le (actSeq R J T 0) (P.sys.actParam (T 0) p₁ J) (P.sys.actParam (T 0) p₂ J) :=
      P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
    have hark : 1 + a'.rk ≤ (PrefixTest.mkCommand P.sys Z.sys (Gz ++ [PrefixTest.reject a'])).rk := by
      have := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject a')
        (Δ := Gz ++ [PrefixTest.reject a']) (by simp)
      dsimp [PrefixTest.mkCommand, PrefixTest.reject] at this ⊢; omega
    have hJT_ka : IsPrefix s (1 + a'.rk) (actSeq R J T) := (hpre.act R J hJT).take hark
    apply h₁ J hJ hJT
    refine ⟨z, hz, ?_⟩
    have hGz2 : ∀ G ∈ Gz, G.holds (P.sys.actParam (T 0) p₂ J, z) (actSeq R J T) :=
      fun G hG => hall G (List.mem_append_left _ hG)
    have hGz1 := (hGz_indep (actSeq R J T) _ _ z hJle).mpr hGz2
    intro B hB
    rcases List.mem_append.mp hB with hG | hA
    · exact hGz1 B hG
    · simp only [List.mem_singleton] at hA
      rw [hA]
      exact reject_anti_of_mono (P := P.prod Z) ha' hJT_ka
        (p₁ := (P.sys.actParam (T 0) p₁ J, z)) (p₂ := (P.sys.actParam (T 0) p₂ J, z))
        ⟨hJp1, hz⟩ ⟨hJp2, hz⟩ ⟨hJle, Z.le_refl hz⟩
        (hall (PrefixTest.reject a') (List.mem_append_right _ (by simp)))

/-- Two-reversal monotonicity for the 2-constituent conjunction `(6.2)` schema. -/
theorem schema_two_signs_mono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd}
    (a₁ a'₁ a₂ a'₂ : PrefixTest P.sys)
    (ha₁ : IsParamMono a₁) (ha'₁ : IsParamMono a'₁)
    (ha₂ : IsParamMono a₂) (ha'₂ : IsParamMono a'₂) :
    IsParamMono (PrefixTest.reject (mkUnboundCmd [a₁, a₂])) ∧
    IsParamMono (mkUnboundCmd [PrefixTest.reject a'₁, PrefixTest.reject a'₂]) := by
  have hCpos_anti : ∀ {T : Nat → Nat} {p₁ p₂ : P.sys.Carrier},
      IsPrefix s (mkUnboundCmd [a₁, a₂]).rk T →
      P.sys.ValidAt (T 0) p₁ → P.sys.ValidAt (T 0) p₂ →
      P.le (T 0) p₁ p₂ →
      (mkUnboundCmd [a₁, a₂]).holds p₂ T → (mkUnboundCmd [a₁, a₂]).holds p₁ T := by
    intro T p₁ p₂ hpre hp₁ hp₂ hle h₂ J hJ hJT ⟨u, hu, hall⟩
    have hJT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT
    have hJp1 := P.sys.actParam_valid hp₁ hJ hJT0_sat
    have hJp2 := P.sys.actParam_valid hp₂ hJ hJT0_sat
    have hJle := P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
    have h1rk : a₁.rk ≤ (mkUnboundCmd [a₁, a₂]).rk := by
      rw [mkUnboundCmd_rk]
      have := PrefixTest.mem_rk_le_maxRank (A := a₁) (Δ := [a₁, a₂]) (by simp); omega
    have h2rk : a₂.rk ≤ (mkUnboundCmd [a₁, a₂]).rk := by
      rw [mkUnboundCmd_rk]
      have := PrefixTest.mem_rk_le_maxRank (A := a₂) (Δ := [a₁, a₂]) (by simp); omega
    have hJT := hpre.act R J hJT
    apply h₂ J hJ hJT.2
    refine ⟨u, hu, ?_⟩
    intro B hB
    rcases List.mem_map.mp hB with ⟨A, hA, hBA⟩
    rw [← hBA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with hA1 | hA2
    · rw [hA1]
      exact ha₁ (hJT.take h1rk) hJp1 hJp2 hJle (hall a₁.wkUnit (by simp))
    · rw [hA2]
      exact ha₂ (hJT.take h2rk) hJp1 hJp2 hJle (hall a₂.wkUnit (by simp))
  refine ⟨?_, ?_⟩
  · intro T p₁ p₂ hpre hp₁ hp₂ hle h₁ J hJ hJT hc₂
    have hJT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT
    have hJp1 := P.sys.actParam_valid hp₁ hJ hJT0_sat
    have hJp2 := P.sys.actParam_valid hp₂ hJ hJT0_sat
    have hJle := P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
    have hJT_c : IsPrefix s (mkUnboundCmd [a₁, a₂]).rk (actSeq R J T) :=
      (hpre.act R J hJT).take (by dsimp [PrefixTest.reject]; omega)
    exact h₁ J hJ hJT (hCpos_anti hJT_c hJp1 hJp2 hJle hc₂)
  · intro T p₁ p₂ hpre hp₁ hp₂ hle h₁ J hJ hJT ⟨u, hu, hall⟩
    have hJT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT
    have hJp1 := P.sys.actParam_valid hp₁ hJ hJT0_sat
    have hJp2 := P.sys.actParam_valid hp₂ hJ hJT0_sat
    have hJle := P.le_slot hp₁ hp₂ hle hJ (Nat.le_refl _) hJT0_sat
    have hJT := hpre.act R J hJT
    have h1rk : 1 + a'₁.rk ≤ (mkUnboundCmd [PrefixTest.reject a'₁, PrefixTest.reject a'₂]).rk := by
      rw [mkUnboundCmd_rk]
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject a'₁)
        (Δ := [PrefixTest.reject a'₁, PrefixTest.reject a'₂]) (by simp)
      have hrej : (PrefixTest.reject a'₁).rk = 1 + a'₁.rk := rfl
      omega
    have h2rk : 1 + a'₂.rk ≤ (mkUnboundCmd [PrefixTest.reject a'₁, PrefixTest.reject a'₂]).rk := by
      rw [mkUnboundCmd_rk]
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject a'₂)
        (Δ := [PrefixTest.reject a'₁, PrefixTest.reject a'₂]) (by simp)
      have hrej : (PrefixTest.reject a'₂).rk = 1 + a'₂.rk := rfl
      omega
    apply h₁ J hJ hJT.2
    refine ⟨u, hu, ?_⟩
    intro B hB
    rcases List.mem_map.mp hB with ⟨A, hA, hBA⟩
    rw [← hBA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with hA1 | hA2
    · rw [hA1]
      exact reject_anti_of_mono ha'₁ (hJT.take h1rk) hJp1 hJp2 hJle
        (hall (PrefixTest.reject a'₁).wkUnit (by simp))
    · rw [hA2]
      exact reject_anti_of_mono ha'₂ (hJT.take h2rk) hJp1 hJp2 hJle
        (hall (PrefixTest.reject a'₂).wkUnit (by simp))

/-- Both signs of every formula in the auxiliary language are increasing in free labels
    at fixed cell (`labels.tex` lines 129–133). -/
theorem formula_signs_mono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula P) :
    IsParamMono φ.D_pos ∧ IsParamMono φ.D_neg := by
  induction φ with
  | atomR fZ fx fy =>
    constructor
    · intro T p₁ p₂ hpre hp₁ hp₂ hle h
      exact (read_mono_all hpre (fZ.valid hp₁) (fZ.valid hp₂)
        (fx.valid hp₁) (fx.valid hp₂) (fy.valid hp₁) (fy.valid hp₂)
        (fZ.mono hp₁ hp₂ hle) (fx.mono hp₁ hp₂ hle) (fy.mono hp₁ hp₂ hle)).1 h
    · intro T p₁ p₂ hpre hp₁ hp₂ hle h
      exact (read_mono_all hpre (fZ.valid hp₁) (fZ.valid hp₂)
        (fx.valid hp₁) (fx.valid hp₂) (fy.valid hp₁) (fy.valid hp₂)
        (fZ.mono hp₁ hp₂ hle) (fx.mono hp₁ hp₂ hle) (fy.mono hp₁ hp₂ hle)).2 h
  | atom0 at0 =>
    constructor
    · intro _ p₁ p₂ _ hp₁ hp₂ hle h
      exact (at0.le_inv hp₁ hp₂ hle).mp h
    · intro _ p₁ p₂ _ hp₁ hp₂ hle h
      intro hbad
      exact h ((at0.le_inv hp₁ hp₂ hle).mpr hbad)
  | neg φ ih =>
    exact ⟨ih.2, ih.1⟩
  | conj φ₁ φ₂ ih₁ ih₂ =>
    exact schema_two_signs_mono φ₁.D_pos φ₁.D_neg φ₂.D_pos φ₂.D_neg ih₁.1 ih₁.2 ih₂.1 ih₂.2
  | exLabel φ ih =>
    exact schema_one_signs_mono (Z := PreorderedParams.labels bd)
      ((fullQualTests bd).map (PrefixTest.snd (P := _)))
      (fun _ _ _ _ _ => ⟨fun h G hG => by
        rcases List.mem_map.mp hG with ⟨A, hA, rfl⟩
        exact h A.snd (List.mem_map_of_mem hA),
        fun h G hG => by
        rcases List.mem_map.mp hG with ⟨A, hA, rfl⟩
        exact h A.snd (List.mem_map_of_mem hA)⟩)
      φ.D_pos φ.D_neg ih.1 ih.2
  | exCell φ ih =>
    exact schema_one_signs_mono (Z := PreorderedParams.cells bd)
      [(PrefixTest.cellEligTest bd).snd (P := _)]
      (fun _ _ _ _ _ => ⟨fun h G hG => by
        simp only [List.mem_singleton] at hG; rw [hG]
        exact h _ (List.Mem.head _),
        fun h G hG => by
        simp only [List.mem_singleton] at hG; rw [hG]
        exact h _ (List.Mem.head _)⟩)
      φ.D_pos φ.D_neg ih.1 ih.2
  | exNum φ ih =>
    exact schema_one_signs_mono (Z := PreorderedParams.numbers bd)
      [] (fun _ _ _ _ _ => Iff.intro (fun _ _ hG => by cases hG) (fun _ _ hG => by cases hG))
      φ.D_pos φ.D_neg ih.1 ih.2

/-! ### Master `(6.2)` Complementarity Combinators & `Lemma 6.2` (`sign:dual`, `4m + 5`) -/

/-- Two tests `a, a'` are complementary within `m` edges under premise list `Γ` (`labels.tex` line 134). -/
def Complementary {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (Γ : List (PrefixTest P)) (a a' : PrefixTest P) (m : Nat) : Prop :=
  PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P) (a :: a' :: Γ) m ∧
  PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P)
    (PrefixTest.reject a :: PrefixTest.reject a' :: Γ) m

theorem Complementary.mono_edges {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} {Γ : List (PrefixTest P)} {a a' : PrefixTest P} {m m' : Nat}
    (h : Complementary Γ a a' m) (hle : m ≤ m') : Complementary Γ a a' m' :=
  ⟨h.1.mono_edges hle, h.2.mono_edges hle⟩

theorem Complementary.swap {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} {Γ : List (PrefixTest P)} {a a' : PrefixTest P} {m : Nat}
    (h : Complementary Γ a a' m) : Complementary Γ a' a m := by
  refine ⟨?_, ?_⟩
  · intro ch p hp hctx hΓ
    apply h.1 ch p hp hctx
    intro G hG
    rcases List.mem_cons.mp hG with hG0 | h1
    · rw [hG0]; exact hΓ a (List.Mem.tail _ (List.Mem.head _))
    · rcases List.mem_cons.mp h1 with hG1 | h2
      · rw [hG1]; exact hΓ a' (List.Mem.head _)
      · exact hΓ G (List.Mem.tail _ (List.Mem.tail _ h2))
  · intro ch p hp hctx hΓ
    apply h.2 ch p hp hctx
    intro G hG
    rcases List.mem_cons.mp hG with hG0 | h1
    · rw [hG0]; exact hΓ (PrefixTest.reject a) (List.Mem.tail _ (List.Mem.head _))
    · rcases List.mem_cons.mp h1 with hG1 | h2
      · rw [hG1]; exact hΓ (PrefixTest.reject a') (List.Mem.head _)
      · exact hΓ G (List.Mem.tail _ (List.Mem.tail _ h2))

/-- Explicit recursive edge bound `compBound e` for `Lemma 6.2` (`labels.tex` line 161):
    `compBound 0 = 1`, `compBound (e + 1) = 4 * compBound e + 5`. -/
def compBound : Nat → Nat
  | 0 => 1
  | e + 1 => 4 * compBound e + 5

theorem compBound_mono {e₁ e₂ : Nat} (h : e₁ ≤ e₂) : compBound e₁ ≤ compBound e₂ := by
  induction e₂ with
  | zero =>
    have : e₁ = 0 := Nat.eq_zero_of_le_zero h; subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have hk := ih (by omega)
      dsimp [compBound]; omega

/-- Master 1-constituent `(6.2)` schema (`labels.tex` lines 121–124 & 148–161):
    Covers `exLabel`, `exCell`, `exNum`, AND §6.3 guarded signs `B^±` (`Z = Unit, Gz = E`)!
    Proves complementarity in `m + 3` edges (hence `≤ 4 * m + 5`). -/
theorem signs_schema_one_sharp {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P Z : SlotSystem bd}
    (Γ : List (PrefixTest P))
    (Gz : List (PrefixTest (P.prod Z)))
    (a a' : PrefixTest (P.prod Z)) (m : Nat)
    (hH_Γ : ∀ G ∈ Γ, G.rk ≤ bd.H)
    (hH_Gz : ∀ G ∈ Gz, G.rk ≤ bd.H)
    (hH_Dpos : 1 + (PrefixTest.reject (PrefixTest.mkCommand P Z (Gz ++ [a]))).rk ≤ bd.H)
    (hH_Dneg : 1 + (PrefixTest.mkCommand P Z (Gz ++ [PrefixTest.reject a'])).rk ≤ bd.H)
    (hcomp : Complementary (Γ.map PrefixTest.wk ++ Gz) a a' m) :
    Complementary Γ
      (PrefixTest.reject (PrefixTest.mkCommand P Z (Gz ++ [a])))
      (PrefixTest.mkCommand P Z (Gz ++ [PrefixTest.reject a']))
      (m + 3) := by
  let Cpos := PrefixTest.mkCommand P Z (Gz ++ [a])
  let Dpos := PrefixTest.reject Cpos
  let Dneg := PrefixTest.mkCommand P Z (Gz ++ [PrefixTest.reject a'])
  have hDpos_eq : Dpos.rk = 1 + Cpos.rk := rfl
  have hH_Dpos' : 1 + Dpos.rk ≤ bd.H := hH_Dpos
  have hH_Dneg' : 1 + Dneg.rk ≤ bd.H := hH_Dneg
  have hCpos_rk : Cpos.rk ≤ bd.H := by omega
  have hDpos_rk : Dpos.rk ≤ bd.H := by omega
  have hDneg_rk : Dneg.rk ≤ bd.H := by omega
  have hKa'_rk : 1 + a'.rk ≤ bd.H := by
    have := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject a')
      (Δ := Gz ++ [PrefixTest.reject a']) (by simp)
    dsimp [Dneg, PrefixTest.mkCommand, PrefixTest.reject] at hH_Dneg this; omega
  have hKa_rk : 1 + a.rk ≤ bd.H := by
    have := PrefixTest.mem_rk_le_maxRank (A := a) (Δ := Gz ++ [a]) (by simp)
    dsimp [Dpos, Cpos, PrefixTest.mkCommand, PrefixTest.reject] at hH_Dpos this; omega
  have hH_wk : ∀ G ∈ Γ.map PrefixTest.wk ++ Gz, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_append.mp hG with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨B, hB, rfl⟩; exact hH_Γ B hB
    · exact hH_Gz G h2
  refine ⟨?_, ?_⟩
  · -- Part 1: `Dpos, Dneg, Γ` closes in `m + 2 ≤ m + 3` edges!
    refine PrefixTest.FinCloses.mono_edges (m := m + 2) ?_ (by omega)
    have hGenCpos : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial P)
        (Dneg :: Γ) Cpos ((m + 1) + 1) := by
      apply PrefixTest.lemma53_compression (PrefixTest.ChainContext.trivial P)
        (Dneg :: Γ) (Gz ++ [a]) (m + 1)
      · intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | hrest
        · rw [_heq_hd]; exact hDneg_rk
        · exact hH_Γ G hrest
      · exact hCpos_rk
      · intro ch p z hp hz _ hΓD hGza
        have hKa' := PrefixTest.lemma53_compression_reject
          (PrefixTest.ChainContext.trivial (P.prod Z))
          (a :: (Γ.map PrefixTest.wk ++ Gz)) a' m
          (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | hr
            · rw [_heq_hd]; omega
            · exact hH_wk G hr)
          hKa'_rk
          (fun ch0 pz hpz _ h0 ha' => hcomp.1 ch0 pz hpz trivial (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | h1
            · rw [_heq_hd]; exact h0 a (List.Mem.head _)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact ha'
              · exact h0 G (List.Mem.tail _ h2)))
          ch (p, z) ⟨hp, hz⟩ trivial
          (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | hr
            · rw [_heq_hd]; exact hGza a (List.mem_append_right _ (by simp))
            · rcases List.mem_append.mp hr with h1 | h2
              · rcases List.mem_map.mp h1 with ⟨B, hB, rfl⟩
                exact hΓD B (List.Mem.tail _ hB)
              · exact hGza G (List.mem_append_left _ h2))
        have hDneg_end := PrefixTest.pass_chain Dneg ch hDneg_rk hp (hΓD Dneg (List.Mem.head _))
        have hm1_avail := ch.avail_at (Nat.le_refl (m + 1))
        have h0m1 := ch.time_le (Nat.zero_le _) (Nat.le_refl (m + 1))
        have hT0s := hm1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)
        exact PrefixTest.cmd_close_immediate (Gz ++ [PrefixTest.reject a'])
          (hm1_avail.isCol.take hDneg_rk)
          (P.extParam_valid hp h0m1 hT0s)
          (Z.extParam_valid hz h0m1 hT0s)
          hDneg_end
          (fun B hB => by
            rcases List.mem_append.mp hB with h1 | h2
            · exact PrefixTest.pass_chain B ch (hH_Gz B h1) ⟨hp, hz⟩
                (hGza B (List.mem_append_left _ h1))
            · simp only [List.mem_singleton] at h2; subst h2
              exact hKa')
    intro ch p hp _ hall
    have hCpos_end := hGenCpos ch p hp trivial (fun G hG => by
      rcases List.mem_cons.mp hG with _heq_hd | hr
      · rw [_heq_hd]; exact hall Dneg (List.Mem.tail _ (List.Mem.head _))
      · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
    have hDpos_end := PrefixTest.pass_chain Dpos ch hDpos_rk hp (hall Dpos (List.Mem.head _))
    have hm2_avail := ch.avail_at (Nat.le_refl (m + 2))
    exact PrefixTest.reject_close_immediate Cpos
      (hm2_avail.isCol.take hDpos_rk)
      (P.extParam_valid hp (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hm2_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hDpos_end hCpos_end
  · -- Part 2: `K Dpos, K Dneg, Γ` closes in `(1 + 1 + m) + 1 = m + 3` edges!
    let Θ : List (PrefixTest (P.prod Z)) :=
      PrefixTest.reject a' :: (PrefixTest.reject Dpos).wk :: (Γ.map PrefixTest.wk ++ Gz)
    have hH_Θ : ∀ G ∈ Θ, G.rk ≤ bd.H := by
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact hKa'_rk
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hH_Dpos
        · exact hH_wk G h2
    have hBr_a : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial (P.prod Z)) (a :: Θ) 1 := by
      intro ch pz ⟨hp, hz⟩ _ h0
      have hGenDpos := PrefixTest.lemma53_compression_reject
        (PrefixTest.ChainContext.trivial (P.prod Z))
        (a :: Gz) Cpos.wk 0
        (fun G hG => by
          rcases List.mem_cons.mp hG with _heq_hd | hr
          · rw [_heq_hd]; omega
          · exact hH_Gz G hr)
        hDpos_rk
        (fun ch0 pz0 ⟨hp0, hz0⟩ _ h0a hcpos0 =>
          PrefixTest.cmd_close_immediate (Gz ++ [a])
            (ch0.avail_zero.isCol.take hCpos_rk) hp0 hz0 hcpos0
            (fun B hB => by
              rcases List.mem_append.mp hB with h1 | h2
              · exact h0a B (List.Mem.tail _ h1)
              · simp only [List.mem_singleton] at h2; rw [h2]
                exact h0a a (List.Mem.head _)))
        ch pz ⟨hp, hz⟩ trivial
        (fun G hG => by
          rcases List.mem_cons.mp hG with _heq_hd | hr
          · rw [_heq_hd]; exact h0 a (List.Mem.head _)
          · exact h0 G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ hr)))))
      have hKDpos_end := PrefixTest.pass_chain (PrefixTest.reject Dpos).wk ch hH_Dpos ⟨hp, hz⟩
        (h0 (PrefixTest.reject Dpos).wk (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      have h1_avail := ch.avail_at (Nat.le_refl 1)
      have h01 := ch.time_le (Nat.zero_le 1) (Nat.le_refl 1)
      have hT0s := h1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)
      exact PrefixTest.reject_close_immediate Dpos
        (h1_avail.isCol.take hH_Dpos)
        (P.extParam_valid hp h01 hT0s)
        hKDpos_end hGenDpos
    have hBr_a' : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial (P.prod Z)) (a' :: Θ) 0 := by
      intro ch pz hpz _ h0
      exact PrefixTest.reject_close_immediate a'
        (ch.avail_zero.isCol.take hKa'_rk) hpz
        (h0 (PrefixTest.reject a') (List.Mem.tail _ (List.Mem.head _)))
        (h0 a' (List.Mem.head _))
    have hDual_Θ : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial (P.prod Z))
        (PrefixTest.reject a :: PrefixTest.reject a' :: Θ) m := by
      intro ch pz hpz _ h0
      apply hcomp.2 ch pz hpz trivial
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact h0 (PrefixTest.reject a) (List.Mem.head _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact h0 (PrefixTest.reject a') (List.Mem.tail _ (List.Mem.head _))
        · exact h0 G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h2))))
    have hΘ_close : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial (P.prod Z)) Θ (m + 2) := by
      have hb := PrefixTest.branch_closes Θ a a' hH_Θ hKa_rk hKa'_rk hBr_a hBr_a' hDual_Θ
      exact hb.mono_edges (by simp; omega)
    have hGenDneg : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial P)
        (PrefixTest.reject Dpos :: Γ) Dneg ((m + 2) + 1) := by
      apply PrefixTest.lemma53_compression (PrefixTest.ChainContext.trivial P)
        (PrefixTest.reject Dpos :: Γ) (Gz ++ [PrefixTest.reject a']) (m + 2)
      · intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | hr
        · rw [_heq_hd]; exact hH_Dpos
        · exact hH_Γ G hr
      · exact hDneg_rk
      · intro ch p z hp hz _ hΓK hGzKa'
        apply hΘ_close ch (p, z) ⟨hp, hz⟩ trivial
        intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | h1
        · rw [_heq_hd]; exact hGzKa' (PrefixTest.reject a') (List.mem_append_right _ (by simp))
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hΓK (PrefixTest.reject Dpos) (List.Mem.head _)
          · rcases List.mem_append.mp h2 with h3 | h4
            · rcases List.mem_map.mp h3 with ⟨B, hB, rfl⟩
              exact hΓK B (List.Mem.tail _ hB)
            · exact hGzKa' G (List.mem_append_left _ h4)
    intro ch p hp _ hall
    have hDneg_end := hGenDneg ch p hp trivial (fun G hG => by
      rcases List.mem_cons.mp hG with _heq_hd | hr
      · rw [_heq_hd]; exact hall (PrefixTest.reject Dpos) (List.Mem.head _)
      · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
    have hKDneg_end := PrefixTest.pass_chain (PrefixTest.reject Dneg) ch hH_Dneg hp
      (hall (PrefixTest.reject Dneg) (List.Mem.tail _ (List.Mem.head _)))
    have hm3_avail := ch.avail_at (Nat.le_refl (m + 3))
    exact PrefixTest.reject_close_immediate Dneg
      (hm3_avail.isCol.take hH_Dneg)
      (P.extParam_valid hp (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hm3_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hKDneg_end hDneg_end

/-- Master 2-constituent `(6.2)` conjunction schema (`labels.tex` lines 125 & 148–161):
    Proves complementarity in `2 * m + 4 ≤ 4 * m + 5` edges. -/
theorem signs_schema_two_sharp {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd}
    (Γ : List (PrefixTest P))
    (a₁ a'₁ a₂ a'₂ : PrefixTest P) (m : Nat)
    (hH_Γ : ∀ G ∈ Γ, G.rk ≤ bd.H)
    (hH_Dpos : 1 + (PrefixTest.reject (mkUnboundCmd [a₁, a₂])).rk ≤ bd.H)
    (hH_Dneg : 1 + (mkUnboundCmd [PrefixTest.reject a'₁, PrefixTest.reject a'₂]).rk ≤ bd.H)
    (hcomp₁ : Complementary Γ a₁ a'₁ m)
    (hcomp₂ : Complementary Γ a₂ a'₂ m) :
    Complementary Γ
      (PrefixTest.reject (mkUnboundCmd [a₁, a₂]))
      (mkUnboundCmd [PrefixTest.reject a'₁, PrefixTest.reject a'₂])
      (2 * m + 4) := by
  let Cpos := mkUnboundCmd [a₁, a₂]
  let Dpos := PrefixTest.reject Cpos
  let Dneg := mkUnboundCmd [PrefixTest.reject a'₁, PrefixTest.reject a'₂]
  have hDpos_eq : Dpos.rk = 1 + Cpos.rk := rfl
  have hH_Dpos' : 1 + Dpos.rk ≤ bd.H := hH_Dpos
  have hH_Dneg' : 1 + Dneg.rk ≤ bd.H := hH_Dneg
  have hCpos_rk : Cpos.rk ≤ bd.H := by omega
  have hDpos_rk : Dpos.rk ≤ bd.H := by omega
  have hDneg_rk : Dneg.rk ≤ bd.H := by omega
  have hKa1_rk : 1 + a₁.rk ≤ bd.H := by
    have := PrefixTest.mem_rk_le_maxRank (A := a₁) (Δ := [a₁, a₂]) (by simp)
    rw [mkUnboundCmd_rk] at hCpos_rk; omega
  have hKa2_rk : 1 + a₂.rk ≤ bd.H := by
    have := PrefixTest.mem_rk_le_maxRank (A := a₂) (Δ := [a₁, a₂]) (by simp)
    rw [mkUnboundCmd_rk] at hCpos_rk; omega
  have hKa'1_rk : 1 + a'₁.rk ≤ bd.H := by
    have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject a'₁)
      (Δ := [PrefixTest.reject a'₁, PrefixTest.reject a'₂]) (by simp)
    have h1 : Dneg.rk = 1 + PrefixTest.maxRank [PrefixTest.reject a'₁, PrefixTest.reject a'₂] :=
      mkUnboundCmd_rk _
    have h2 : (PrefixTest.reject a'₁).rk = 1 + a'₁.rk := rfl
    omega
  have hKa'2_rk : 1 + a'₂.rk ≤ bd.H := by
    have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject a'₂)
      (Δ := [PrefixTest.reject a'₁, PrefixTest.reject a'₂]) (by simp)
    have h1 : Dneg.rk = 1 + PrefixTest.maxRank [PrefixTest.reject a'₁, PrefixTest.reject a'₂] :=
      mkUnboundCmd_rk _
    have h2 : (PrefixTest.reject a'₂).rk = 1 + a'₂.rk := rfl
    omega
  refine ⟨?_, ?_⟩
  · -- Part 1: `Dpos, Dneg, Γ` closes in `m + 2 ≤ 2 * m + 4` edges!
    refine PrefixTest.FinCloses.mono_edges (m := m + 2) ?_ (by omega)
    have hGenCpos : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial P)
        (Dneg :: Γ) Cpos ((m + 1) + 1) := by
      apply unbound_compression (PrefixTest.ChainContext.trivial P) (Dneg :: Γ) [a₁, a₂] (m + 1)
      · intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | hr
        · rw [_heq_hd]; exact hDneg_rk
        · exact hH_Γ G hr
      · rw [← mkUnboundCmd_rk]; exact hCpos_rk
      · intro ch p hp _ hΓD ha12
        have hKa'1 := PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial P)
          (a₁ :: Γ) a'₁ m
          (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | hr
            · rw [_heq_hd]; omega
            · exact hH_Γ G hr)
          hKa'1_rk
          (fun ch0 p0 hp0 _ h0 ha' => hcomp₁.1 ch0 p0 hp0 trivial (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | h1
            · rw [_heq_hd]; exact h0 a₁ (List.Mem.head _)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact ha'
              · exact h0 G (List.Mem.tail _ h2)))
          ch p hp trivial
          (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | hr
            · rw [_heq_hd]; exact ha12 a₁ (by simp)
            · exact hΓD G (List.Mem.tail _ hr))
        have hKa'2 := PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial P)
          (a₂ :: Γ) a'₂ m
          (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | hr
            · rw [_heq_hd]; omega
            · exact hH_Γ G hr)
          hKa'2_rk
          (fun ch0 p0 hp0 _ h0 ha' => hcomp₂.1 ch0 p0 hp0 trivial (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | h1
            · rw [_heq_hd]; exact h0 a₂ (List.Mem.head _)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact ha'
              · exact h0 G (List.Mem.tail _ h2)))
          ch p hp trivial
          (fun G hG => by
            rcases List.mem_cons.mp hG with _heq_hd | hr
            · rw [_heq_hd]; exact ha12 a₂ (by simp)
            · exact hΓD G (List.Mem.tail _ hr))
        have hDneg_end := PrefixTest.pass_chain Dneg ch hDneg_rk hp (hΓD Dneg (List.Mem.head _))
        have hm1_avail := ch.avail_at (Nat.le_refl (m + 1))
        exact unbound_close_immediate [PrefixTest.reject a'₁, PrefixTest.reject a'₂]
          (hm1_avail.isCol.take (by rw [← mkUnboundCmd_rk]; exact hDneg_rk))
          (P.extParam_valid hp (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
            (hm1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
          hDneg_end
          (fun B hB => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl
            · exact hKa'1
            · exact hKa'2)
    intro ch p hp _ hall
    have hCpos_end := hGenCpos ch p hp trivial (fun G hG => by
      rcases List.mem_cons.mp hG with _heq_hd | hr
      · rw [_heq_hd]; exact hall Dneg (List.Mem.tail _ (List.Mem.head _))
      · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
    have hDpos_end := PrefixTest.pass_chain Dpos ch hDpos_rk hp (hall Dpos (List.Mem.head _))
    have hm2_avail := ch.avail_at (Nat.le_refl (m + 2))
    exact PrefixTest.reject_close_immediate Cpos
      (hm2_avail.isCol.take hDpos_rk)
      (P.extParam_valid hp (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hm2_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hDpos_end hCpos_end
  · -- Part 2: `K Dpos, K Dneg, Γ` closes in `2 * m + 4` edges!
    let Θ : List (PrefixTest P) :=
      PrefixTest.reject a'₁ :: PrefixTest.reject a'₂ :: PrefixTest.reject Dpos :: Γ
    have hH_Θ : ∀ G ∈ Θ, G.rk ≤ bd.H := by
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact hKa'1_rk
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hKa'2_rk
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hH_Dpos
          · exact hH_Γ G h3
    have hBr_a12 : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P) (a₂ :: a₁ :: Θ) 1 := by
      intro ch p hp _ h0
      have hGenDpos := PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial P)
        [a₁, a₂] Cpos 0
        (fun G hG => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
          rcases hG with hG1 | hG2
          · rw [hG1]; omega
          · rw [hG2]; omega)
        hDpos_rk
        (fun ch0 p0 hp0 _ ha120 hcpos0 =>
          unbound_close_immediate [a₁, a₂]
            (ch0.avail_zero.isCol.take (by rw [← mkUnboundCmd_rk]; exact hCpos_rk))
            hp0 hcpos0 ha120)
        ch p hp trivial
        (fun G hG => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
          rcases hG with hG1 | hG2
          · rw [hG1]; exact h0 a₁ (List.Mem.tail _ (List.Mem.head _))
          · rw [hG2]; exact h0 a₂ (List.Mem.head _))
      have hKDpos_end := PrefixTest.pass_chain (PrefixTest.reject Dpos) ch hH_Dpos hp
        (h0 (PrefixTest.reject Dpos)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      have h1_avail := ch.avail_at (Nat.le_refl 1)
      exact PrefixTest.reject_close_immediate Dpos
        (h1_avail.isCol.take hH_Dpos)
        (P.extParam_valid hp (ch.time_le (Nat.zero_le 1) (Nat.le_refl 1))
          (h1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
        hKDpos_end hGenDpos
    have hBr_a'2 : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P) (a'₂ :: a₁ :: Θ) 0 := by
      intro ch p hp _ h0
      exact PrefixTest.reject_close_immediate a'₂ (ch.avail_zero.isCol.take hKa'2_rk) hp
        (h0 (PrefixTest.reject a'₂)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        (h0 a'₂ (List.Mem.head _))
    have hDual_2 : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P)
        (PrefixTest.reject a₂ :: PrefixTest.reject a'₂ :: a₁ :: Θ) m := by
      intro ch p hp _ h0
      apply hcomp₂.2 ch p hp trivial
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact h0 (PrefixTest.reject a₂) (List.Mem.head _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact h0 (PrefixTest.reject a'₂) (List.Mem.tail _ (List.Mem.head _))
        · exact h0 G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h2))))))
    have ha1_close : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P) (a₁ :: Θ) (m + 2) := by
      have hb := PrefixTest.branch_closes (a₁ :: Θ) a₂ a'₂
        (fun G hG => by
          rcases List.mem_cons.mp hG with _heq_hd | hr
          · rw [_heq_hd]; omega
          · exact hH_Θ G hr)
        hKa2_rk hKa'2_rk hBr_a12 hBr_a'2 hDual_2
      exact hb.mono_edges (by simp; omega)
    have ha'1_close : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P) (a'₁ :: Θ) 0 := by
      intro ch p hp _ h0
      exact PrefixTest.reject_close_immediate a'₁ (ch.avail_zero.isCol.take hKa'1_rk) hp
        (h0 (PrefixTest.reject a'₁) (List.Mem.tail _ (List.Mem.head _)))
        (h0 a'₁ (List.Mem.head _))
    have hDual_1 : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P)
        (PrefixTest.reject a₁ :: PrefixTest.reject a'₁ :: Θ) m := by
      intro ch p hp _ h0
      apply hcomp₁.2 ch p hp trivial
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact h0 (PrefixTest.reject a₁) (List.Mem.head _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact h0 (PrefixTest.reject a'₁) (List.Mem.tail _ (List.Mem.head _))
        · exact h0 G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ h2)))))
    have hΘ_close : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial P) Θ (2 * m + 3) := by
      have hb := PrefixTest.branch_closes Θ a₁ a'₁ hH_Θ hKa1_rk hKa'1_rk
        ha1_close ha'1_close hDual_1
      exact hb.mono_edges (by simp; omega)
    have hGenDneg : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial P)
        (PrefixTest.reject Dpos :: Γ) Dneg ((2 * m + 3) + 1) := by
      apply unbound_compression (PrefixTest.ChainContext.trivial P)
        (PrefixTest.reject Dpos :: Γ) [PrefixTest.reject a'₁, PrefixTest.reject a'₂] (2 * m + 3)
      · intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | hr
        · rw [_heq_hd]; exact hH_Dpos
        · exact hH_Γ G hr
      · rw [← mkUnboundCmd_rk]; exact hDneg_rk
      · intro ch p hp _ hΓK hKa12
        apply hΘ_close ch p hp trivial
        intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | h1
        · rw [_heq_hd]; exact hKa12 (PrefixTest.reject a'₁) (by simp)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hKa12 (PrefixTest.reject a'₂) (by simp)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hΓK (PrefixTest.reject Dpos) (List.Mem.head _)
            · exact hΓK G (List.Mem.tail _ h3)
    intro ch p hp _ hall
    have hDneg_end := hGenDneg ch p hp trivial (fun G hG => by
      rcases List.mem_cons.mp hG with _heq_hd | hr
      · rw [_heq_hd]; exact hall (PrefixTest.reject Dpos) (List.Mem.head _)
      · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
    have hKDneg_end := PrefixTest.pass_chain (PrefixTest.reject Dneg) ch hH_Dneg hp
      (hall (PrefixTest.reject Dneg) (List.Mem.tail _ (List.Mem.head _)))
    have hm_avail := ch.avail_at (Nat.le_refl (2 * m + 4))
    exact PrefixTest.reject_close_immediate Dneg
      (hm_avail.isCol.take hH_Dneg)
      (P.extParam_valid hp (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hm_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hKDneg_end hDneg_end

/-- **`Lemma 6.2` (`sign:dual`, `labels.tex` lines 138–162)**:
    With fully qualified parameters (`P.qual`), the dual signs `(D^+_φ, D^-_φ)` of any formula `φ`
    of depth `e = φ.depth` are complementary within `compBound e` edges (`compBound 0 = 1`,
    `compBound (e + 1) = 4 * compBound e + 5`). -/
theorem lemma62_sign_dual {s : Nat} {R : RowSystem s} {bd : BaseData R} :
    ∀ {P : PreorderedParams bd} (φ : Formula P),
      1 + φ.D_pos.rk ≤ bd.H → 1 + φ.D_neg.rk ≤ bd.H →
      Complementary P.qual φ.D_pos φ.D_neg (compBound φ.depth)
  | P, .atomR fZ fx fy, _, _ => by
    refine ⟨?_, ?_⟩
    · intro ch p hp _ hΓ
      have hRp := hΓ _ (List.Mem.head _)
      have hRn := hΓ _ (List.Mem.tail _ (List.Mem.head _))
      have hQp : ∀ Q ∈ P.qual, Q.holds p (ch.col 0) :=
        fun Q hQ => hΓ Q (List.Mem.tail _ (List.Mem.tail _ hQ))
      exact label_reading_clash bd ch.avail_zero (ch.step 0 Nat.zero_lt_one)
        (fZ.valid hp) (fx.valid hp) (fy.valid hp)
        (fZ.qualified hQp) (fx.qualified hQp) (fy.qualified hQp)
        hRp hRn
    · intro ch p hp _ hΓ
      have hKRp := hΓ _ (List.Mem.head _)
      have hKRn := hΓ _ (List.Mem.tail _ (List.Mem.head _))
      have hQp : ∀ Q ∈ P.qual, Q.holds p (ch.col 0) :=
        fun Q hQ => hΓ Q (List.Mem.tail _ (List.Mem.tail _ hQ))
      have hpre3 : IsPrefix s 3 (ch.col 0) :=
        ch.avail_zero.isCol.take (by have := bd.hH; omega)
      have hKRp' : (PrefixTest.reject (readPosTest bd)).holds
          (fZ.eval p, (fx.eval p, fy.eval p)) (ch.col 0) := by
        intro J hJ hJT3 hp3
        apply hKRp J hJ hJT3
        change poolReadPos (fZ.eval (P.sys.actParam (ch.col 0 0) p J))
          (fx.eval (P.sys.actParam (ch.col 0 0) p J))
          (fy.eval (P.sys.actParam (ch.col 0 0) p J)) (actSeq R J (ch.col 0))
        have hJT0_s : R.act J (ch.col 0 0) < s := by
          have hm := R.act_mono J (hpre3.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
            (by have := hpre3.2; omega)
          exact Nat.lt_of_le_of_lt hm hJT3
        unfold SlotSystem.actParam
        rw [fZ.slot_comm hp hJ (Nat.le_refl _) hJT0_s,
          fx.slot_comm hp hJ (Nat.le_refl _) hJT0_s,
          fy.slot_comm hp hJ (Nat.le_refl _) hJT0_s]
        exact hp3
      have hKRn' : (PrefixTest.reject (readNegTest bd)).holds
          (fZ.eval p, (fx.eval p, fy.eval p)) (ch.col 0) := by
        intro J hJ hJT3 hn3
        apply hKRn J hJ hJT3
        change poolReadNeg (fZ.eval (P.sys.actParam (ch.col 0 0) p J))
          (fx.eval (P.sys.actParam (ch.col 0 0) p J))
          (fy.eval (P.sys.actParam (ch.col 0 0) p J)) (actSeq R J (ch.col 0))
        have hJT0_s : R.act J (ch.col 0 0) < s := by
          have hm := R.act_mono J (hpre3.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
            (by have := hpre3.2; omega)
          exact Nat.lt_of_le_of_lt hm hJT3
        unfold SlotSystem.actParam
        rw [fZ.slot_comm hp hJ (Nat.le_refl _) hJT0_s,
          fx.slot_comm hp hJ (Nat.le_refl _) hJT0_s,
          fy.slot_comm hp hJ (Nat.le_refl _) hJT0_s]
        exact hn3
      exact label_reject_clash bd ch.avail_zero
        (fZ.valid hp) (fx.valid hp) (fy.valid hp)
        (fZ.qualified hQp) (fx.qualified hQp) (fy.qualified hQp)
        hKRp' hKRn'
  | _, .atom0 at0, _, _ => by
    refine ⟨?_, ?_⟩
    · intro ch p _ _ hΓ
      have hp0 : at0.pred p := hΓ at0.posTest (List.Mem.head _)
      have hn0 : ¬ at0.pred p := hΓ at0.negTest (List.Mem.tail _ (List.Mem.head _))
      exact hn0 hp0
    · intro ch p hp _ hΓ
      have hKp := hΓ (PrefixTest.reject at0.posTest) (List.Mem.head _)
      have hKn := hΓ (PrefixTest.reject at0.negTest) (List.Mem.tail _ (List.Mem.head _))
      have hpre1 : IsPrefix s 1 (ch.col 0) :=
        ch.avail_zero.isCol.take (by have := bd.hH; omega)
      by_cases hpred : at0.pred p
      · exact PrefixTest.reject_close_immediate at0.posTest hpre1 hp hKp hpred
      · exact PrefixTest.reject_close_immediate at0.negTest hpre1 hp hKn hpred
  | _, .neg φ, hH_pos, hH_neg =>
    (lemma62_sign_dual φ hH_neg hH_pos).swap
  | P, .conj φ₁ φ₂, hH_pos, hH_neg => by
    have hr_pos : (Formula.conj φ₁ φ₂).D_pos.rk = 1 + (mkUnboundCmd [φ₁.D_pos, φ₂.D_pos]).rk := rfl
    have hr_neg : (Formula.conj φ₁ φ₂).D_neg.rk =
        (mkUnboundCmd [PrefixTest.reject φ₁.D_neg, PrefixTest.reject φ₂.D_neg]).rk := rfl
    rw [mkUnboundCmd_rk] at hr_pos hr_neg
    have h1p : 1 + φ₁.D_pos.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank (A := φ₁.D_pos) (Δ := [φ₁.D_pos, φ₂.D_pos]) (by simp)
      omega
    have h2p : 1 + φ₂.D_pos.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank (A := φ₂.D_pos) (Δ := [φ₁.D_pos, φ₂.D_pos]) (by simp)
      omega
    have h1n : 1 + φ₁.D_neg.rk ≤ bd.H := by
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ₁.D_neg)
        (Δ := [PrefixTest.reject φ₁.D_neg, PrefixTest.reject φ₂.D_neg]) (by simp)
      have hr : (PrefixTest.reject φ₁.D_neg).rk = 1 + φ₁.D_neg.rk := rfl
      omega
    have h2n : 1 + φ₂.D_neg.rk ≤ bd.H := by
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ₂.D_neg)
        (Δ := [PrefixTest.reject φ₁.D_neg, PrefixTest.reject φ₂.D_neg]) (by simp)
      have hr : (PrefixTest.reject φ₂.D_neg).rk = 1 + φ₂.D_neg.rk := rfl
      omega
    let m := compBound (Nat.max φ₁.depth φ₂.depth)
    have hc1 := (lemma62_sign_dual φ₁ h1p h1n).mono_edges (compBound_mono (Nat.le_max_left φ₁.depth φ₂.depth))
    have hc2 := (lemma62_sign_dual φ₂ h2p h2n).mono_edges (compBound_mono (Nat.le_max_right φ₁.depth φ₂.depth))
    have hH_qual : ∀ G ∈ P.qual, G.rk ≤ bd.H :=
      fun G hG => Nat.le_trans (P.qual_rk G hG) bd.hH
    have hsharp := signs_schema_two_sharp P.qual φ₁.D_pos φ₁.D_neg φ₂.D_pos φ₂.D_neg m
      hH_qual hH_pos hH_neg hc1 hc2
    have hbound : 2 * m + 4 ≤ compBound (Formula.conj φ₁ φ₂).depth := by
      change 2 * m + 4 ≤ 4 * m + 5; omega
    exact hsharp.mono_edges hbound
  | P, .exLabel φ, hH_pos, hH_neg => by
    let Gz : List (PrefixTest (P.sys.prod (LabelSlotSystem bd))) :=
      (fullQualTests bd).map (PrefixTest.snd (P := P.sys))
    have hr_pos : (Formula.exLabel φ).D_pos.rk = 1 + (1 + PrefixTest.maxRank (Gz ++ [φ.D_pos])) := rfl
    have hr_neg : (Formula.exLabel φ).D_neg.rk =
        1 + PrefixTest.maxRank (Gz ++ [PrefixTest.reject φ.D_neg]) := rfl
    have hp' : 1 + φ.D_pos.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank (A := φ.D_pos) (Δ := Gz ++ [φ.D_pos]) (by simp)
      omega
    have hn' : 1 + φ.D_neg.rk ≤ bd.H := by
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ.D_neg)
        (Δ := Gz ++ [PrefixTest.reject φ.D_neg]) (by simp)
      have hr : (PrefixTest.reject φ.D_neg).rk = 1 + φ.D_neg.rk := rfl
      omega
    have hsharp := signs_schema_one_sharp P.qual Gz
      φ.D_pos φ.D_neg (compBound φ.depth)
      (fun G hG => Nat.le_trans (P.qual_rk G hG) bd.hH)
      (fun G hG => by
        rcases List.mem_map.mp hG with ⟨A, hA, rfl⟩
        exact Nat.le_trans ((PreorderedParams.labels bd).qual_rk A hA) bd.hH)
      hH_pos hH_neg (lemma62_sign_dual φ hp' hn')
    have hbound : compBound φ.depth + 3 ≤ compBound (Formula.exLabel φ).depth := by
      change compBound φ.depth + 3 ≤ 4 * compBound φ.depth + 5; omega
    exact hsharp.mono_edges hbound
  | P, .exCell φ, hH_pos, hH_neg => by
    let Gz : List (PrefixTest (P.sys.prod (SlotSystem.cells bd))) :=
      [(PrefixTest.cellEligTest bd).snd (P := P.sys)]
    have hr_pos : (Formula.exCell φ).D_pos.rk = 1 + (1 + PrefixTest.maxRank (Gz ++ [φ.D_pos])) := rfl
    have hr_neg : (Formula.exCell φ).D_neg.rk =
        1 + PrefixTest.maxRank (Gz ++ [PrefixTest.reject φ.D_neg]) := rfl
    have hp' : 1 + φ.D_pos.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank (A := φ.D_pos) (Δ := Gz ++ [φ.D_pos]) (by simp)
      omega
    have hn' : 1 + φ.D_neg.rk ≤ bd.H := by
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ.D_neg)
        (Δ := Gz ++ [PrefixTest.reject φ.D_neg]) (by simp)
      have hr : (PrefixTest.reject φ.D_neg).rk = 1 + φ.D_neg.rk := rfl
      omega
    have hsharp := signs_schema_one_sharp P.qual Gz
      φ.D_pos φ.D_neg (compBound φ.depth)
      (fun G hG => Nat.le_trans (P.qual_rk G hG) bd.hH)
      (fun G hG => by simp only [Gz, List.mem_singleton] at hG; rw [hG]; exact bd.hH)
      hH_pos hH_neg (lemma62_sign_dual φ hp' hn')
    have hbound : compBound φ.depth + 3 ≤ compBound (Formula.exCell φ).depth := by
      change compBound φ.depth + 3 ≤ 4 * compBound φ.depth + 5; omega
    exact hsharp.mono_edges hbound
  | P, .exNum φ, hH_pos, hH_neg => by
    let Gz : List (PrefixTest (P.sys.prod (SlotSystem.numbers bd))) := []
    have hr_pos : (Formula.exNum φ).D_pos.rk = 1 + (1 + PrefixTest.maxRank (Gz ++ [φ.D_pos])) := rfl
    have hr_neg : (Formula.exNum φ).D_neg.rk =
        1 + PrefixTest.maxRank (Gz ++ [PrefixTest.reject φ.D_neg]) := rfl
    have hp' : 1 + φ.D_pos.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank (A := φ.D_pos) (Δ := Gz ++ [φ.D_pos]) (by simp)
      omega
    have hn' : 1 + φ.D_neg.rk ≤ bd.H := by
      have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ.D_neg)
        (Δ := Gz ++ [PrefixTest.reject φ.D_neg]) (by simp)
      have hr : (PrefixTest.reject φ.D_neg).rk = 1 + φ.D_neg.rk := rfl
      omega
    have hsharp := signs_schema_one_sharp P.qual Gz
      φ.D_pos φ.D_neg (compBound φ.depth)
      (fun G hG => Nat.le_trans (P.qual_rk G hG) bd.hH)
      (fun _ hG => by simp [Gz] at hG)
      hH_pos hH_neg (lemma62_sign_dual φ hp' hn')
    have hbound : compBound φ.depth + 3 ≤ compBound (Formula.exNum φ).depth := by
      change compBound φ.depth + 3 ≤ 4 * compBound φ.depth + 5; omega
    exact hsharp.mono_edges hbound

/-! ### §6.3 Guarded Signs `B^+, B^-` `(6.3)` and 6-Step Alternating Chain `(6.4)` -/

/-- Pair of label arguments `u = (u_1, u_2)` (`labels.tex` line 166). -/
abbrev LabelPairSys {s : Nat} {R : RowSystem s} (bd : BaseData R) : SlotSystem bd :=
  (LabelSlotSystem bd).prod (LabelSlotSystem bd)

/-- Preordered parameter wrapper for a pair of labels `u = (u_1, u_2)`. -/
@[reducible] def LabelPairParams {s : Nat} {R : RowSystem s} (bd : BaseData R) : PreorderedParams bd :=
  (PreorderedParams.labels bd).prod (PreorderedParams.labels bd)

/-- Componentwise preorder `u ≼ v` on label pairs (`labels.tex` lines 182–183). -/
def PairLe {s : Nat} {R : RowSystem s} (bd : BaseData R) (t : Nat)
    (u v : Label s R × Label s R) : Prop :=
  LabelLe bd t u.1 v.1 ∧ LabelLe bd t u.2 v.2

theorem PairLe.refl {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {u : Label s R × Label s R}
    (hu : (LabelPairSys bd).ValidAt t u) : PairLe bd t u u :=
  ⟨LabelLe.refl hu.1, LabelLe.refl hu.2⟩

theorem PairLe.trans {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {u v w : Label s R × Label s R}
    (huv : PairLe bd t u v) (hvw : PairLe bd t v w) : PairLe bd t u w :=
  ⟨LabelLe.trans huv.1 hvw.1, LabelLe.trans huv.2 hvw.2⟩

theorem PairLe.slot {s : Nat} {R : RowSystem s} {bd : BaseData R} {t v : Nat}
    {u₁ u₂ : Label s R × Label s R} {L : R.M}
    (hu₁ : (LabelPairSys bd).ValidAt t u₁) (hu₂ : (LabelPairSys bd).ValidAt t u₂)
    (hle : PairLe bd t u₁ u₂) (hL : InAct bd L) (hLt : R.act L t ≤ v) (hvs : v < s) :
    PairLe bd v ((LabelPairSys bd).slot t u₁ v L) ((LabelPairSys bd).slot t u₂ v L) :=
  ⟨LabelLe.slot hu₁.1 hu₂.1 hle.1 hL hLt hvs, LabelLe.slot hu₁.2 hu₂.2 hle.2 hL hLt hvs⟩

/-- Low qualification `H_u` on a pair of labels `u = (u_1, u_2)` (maxRank 1). -/
def pairLowQualTests {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    List (PrefixTest (LabelPairSys bd)) :=
  (lowQualTests bd).map PrefixTest.wk ++ (lowQualTests bd).map PrefixTest.snd

/-- Cell eligibility list `E = [E_{Cell(u.1)}, E_{Cell(u.2)}]` on `(p, u)` (`labels.tex` line 166). -/
def pairCellEligTests {s : Nat} {R : RowSystem s} (bd : BaseData R)
    (P : SlotSystem bd) : List (PrefixTest (P.prod (LabelPairSys bd))) :=
  [((labelCellEligTest bd).wk (Z := LabelSlotSystem bd)).snd,
   ((labelCellEligTest bd).snd (P := LabelSlotSystem bd)).snd]

/-- Positive guarded sign `B^+ = K [E, D^+_φ]` (`labels.tex` eq. (6.3) `\eqref{guard}`). -/
def guardedPos {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    PrefixTest (P.sys.prod (LabelPairSys bd)) :=
  PrefixTest.reject (mkUnboundCmd (pairCellEligTests bd P.sys ++ [φ.D_pos]))

/-- Negative guarded sign `B^- = [E, K D^-_φ]` (`labels.tex` eq. (6.3) `\eqref{guard}`). -/
def guardedNeg {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    PrefixTest (P.sys.prod (LabelPairSys bd)) :=
  mkUnboundCmd (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg])

/-- Guarded signs `B^+, B^-` are increasing in `(p, u)` (hence `K B^+, K B^-` are decreasing in `u`). -/
theorem guarded_signs_mono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    IsParamMono (P := P.prod (LabelPairParams bd)) (guardedPos φ) ∧
    IsParamMono (P := P.prod (LabelPairParams bd)) (guardedNeg φ) := by
  have ⟨hmp, hmn⟩ := formula_signs_mono φ
  let PU := P.prod (LabelPairParams bd)
  let E1 : PrefixTest (P.sys.prod (LabelPairSys bd)) :=
    ((labelCellEligTest bd).wk (Z := LabelSlotSystem bd)).snd
  let E2 : PrefixTest (P.sys.prod (LabelPairSys bd)) :=
    ((labelCellEligTest bd).snd (P := LabelSlotSystem bd)).snd
  have hcell_inv : ∀ (T : Nat → Nat) (q₁ q₂ : PU.sys.Carrier),
      PU.le (T 0) q₁ q₂ →
      ((∀ G ∈ pairCellEligTests bd P.sys, G.holds q₁ T) ↔
       (∀ G ∈ pairCellEligTests bd P.sys, G.holds q₂ T)) := by
    intro T q₁ q₂ hle
    have hc1 : poolCell q₁.2.1 = poolCell q₂.2.1 := hle.2.1.1
    have hc2 : poolCell q₁.2.2 = poolCell q₂.2.2 := hle.2.2.1
    constructor
    · intro h G hG
      rcases List.mem_cons.mp hG with hG1 | hG2
      · rw [hG1]
        have h0 := h E1 (List.Mem.head _)
        change CellElig bd (poolCell q₂.2.1) T
        rw [← hc1]; exact h0
      · simp only [List.mem_singleton] at hG2
        rw [hG2]
        have h0 := h E2 (List.Mem.tail _ (List.Mem.head _))
        change CellElig bd (poolCell q₂.2.2) T
        rw [← hc2]; exact h0
    · intro h G hG
      rcases List.mem_cons.mp hG with hG1 | hG2
      · rw [hG1]
        have h0 := h E1 (List.Mem.head _)
        change CellElig bd (poolCell q₁.2.1) T
        rw [hc1]; exact h0
      · simp only [List.mem_singleton] at hG2
        rw [hG2]
        have h0 := h E2 (List.Mem.tail _ (List.Mem.head _))
        change CellElig bd (poolCell q₁.2.2) T
        rw [hc2]; exact h0
  have ⟨hm_pos, hm_neg⟩ := schema_one_signs_mono (P := PU) (Z := PreorderedParams.unit bd)
    ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit)
    (fun T q₁ q₂ _ hle => ⟨fun h G hG => by
      rcases List.mem_map.mp hG with ⟨A, hA, rfl⟩
      exact (hcell_inv T q₁ q₂ hle).mp
        (fun B hB => h B.wkUnit (List.mem_map_of_mem hB)) A hA,
      fun h G hG => by
      rcases List.mem_map.mp hG with ⟨A, hA, rfl⟩
      exact (hcell_inv T q₁ q₂ hle).mpr
        (fun B hB => h B.wkUnit (List.mem_map_of_mem hB)) A hA⟩)
    φ.D_pos.wkUnit φ.D_neg.wkUnit
    (fun hpre h1 h2 hle ha => hmp hpre h1.1 h2.1 hle.1 ha)
    (fun hpre h1 h2 hle ha => hmn hpre h1.1 h2.1 hle.1 ha)
  have hlist_p : (pairCellEligTests bd P.sys ++ [φ.D_pos]).map PrefixTest.wkUnit =
      (pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [φ.D_pos.wkUnit] := List.map_append
  have hlist_n : (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]).map PrefixTest.wkUnit =
      (pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [(PrefixTest.reject φ.D_neg).wkUnit] :=
    List.map_append
  have hBp_eq : PrefixTest.reject (PrefixTest.mkCommand PU.sys (SlotSystem.unit bd)
      ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [φ.D_pos.wkUnit])) =
      guardedPos φ := by
    dsimp [guardedPos, mkUnboundCmd]; rw [hlist_p]
  have hBn_holds : ∀ q T,
      (PrefixTest.mkCommand PU.sys (SlotSystem.unit bd)
        ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [PrefixTest.reject φ.D_neg.wkUnit])).holds q T ↔
      (guardedNeg φ).holds q T := by
    intro q T
    dsimp [guardedNeg, mkUnboundCmd]; rw [hlist_n]
    constructor <;> intro h J hJ hJT ⟨u, hu, hall⟩ <;> apply h J hJ hJT ⟨u, hu, ?_⟩ <;>
    · intro B hB
      rcases List.mem_append.mp hB with h1 | h2
      · exact hall B (List.mem_append_left _ h1)
      · simp only [List.mem_singleton] at h2; rw [h2]
        exact hall _ (List.mem_append_right _ (List.Mem.head _))
  rw [hBp_eq] at hm_pos
  refine ⟨hm_pos, ?_⟩
  intro T q₁ q₂ hpre hq₁ hq₂ hle h₁
  exact (hBn_holds q₂ T).mp (hm_neg hpre hq₁ hq₂ hle ((hBn_holds q₁ T).mpr h₁))

/-- Premise list `qualP(vec p) ++ H_u` for low-qualified guarded signs (`labels.tex` lines 166–180). -/
def guardedLowPremises {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) : List (PrefixTest (P.sys.prod (LabelPairSys bd))) :=
  P.qual.map PrefixTest.wk ++ (pairLowQualTests bd).map PrefixTest.snd

/-- Common edge bound `g(φ) = compBound φ.depth + 3` for guarded complementarity and
    un-guarding clashes (`labels.tex` lines 177–180). -/
def guardBound {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) : Nat :=
  compBound φ.depth + 3

/-- **`labels.tex` lines 174–178**:
    Guarded signs `(B^+, B^-)` are complementary within `guardBound φ` edges under
    ONLY `P.qual` and low qualification `H_u` (even before the cells of `u` are eligible!). -/
theorem guarded_complementary {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hH_Bp : 1 + (guardedPos φ).rk ≤ bd.H)
    (hH_Bn : 1 + (guardedNeg φ).rk ≤ bd.H) :
    Complementary (guardedLowPremises P) (guardedPos φ) (guardedNeg φ) (guardBound φ) := by
  let PU := P.prod (LabelPairParams bd)
  have hDp : 1 + φ.D_pos.rk ≤ bd.H := by
    have := PrefixTest.mem_rk_le_maxRank (A := φ.D_pos)
      (Δ := pairCellEligTests bd P.sys ++ [φ.D_pos]) (by simp)
    dsimp [guardedPos, PrefixTest.reject] at hH_Bp
    rw [mkUnboundCmd_rk] at hH_Bp; omega
  have hDn : 1 + φ.D_neg.rk ≤ bd.H := by
    have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ.D_neg)
      (Δ := pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]) (by simp)
    have h1 : (guardedNeg φ).rk = 1 + PrefixTest.maxRank (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]) :=
      mkUnboundCmd_rk _
    have h2 : (PrefixTest.reject φ.D_neg).rk = 1 + φ.D_neg.rk := rfl
    omega
  have hφ_comp := lemma62_sign_dual φ hDp hDn
  -- Lift `hφ_comp` to `(PU.sys).prod Unit` under `(guardedLowPremises P).map wkUnit ++ E.map wkUnit`:
  have hcomp_unit : Complementary
      ((guardedLowPremises P).map PrefixTest.wkUnit ++
       (pairCellEligTests bd P.sys).map PrefixTest.wkUnit)
      φ.D_pos.wkUnit φ.D_neg.wkUnit (compBound φ.depth) := by
    have hmap_qual : ∀ (T : Nat → Nat) (q : PU.sys.Carrier),
        (∀ G ∈ guardedLowPremises P, G.holds q T) →
        (∀ E ∈ pairCellEligTests bd P.sys, E.holds q T) →
        ∀ Q ∈ PU.qual, Q.holds q T := by
      intro T ⟨p, u1, u2⟩ hlow helig Q hQ
      dsimp [PU, PreorderedParams.prod, LabelPairParams] at hQ
      rcases List.mem_append.mp hQ with hP | hU
      · rcases List.mem_map.mp hP with ⟨A, hA, rfl⟩
        exact hlow A.wk (List.mem_append_left _ (List.mem_map_of_mem hA))
      · rcases List.mem_map.mp hU with ⟨B, hB, rfl⟩
        rcases List.mem_append.mp hB with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨C, hC, rfl⟩
          have hC_or : C = PrefixTest.reject (bit1Test bd) ∨ C = bit2Test bd ∨ C = labelCellEligTest bd := by
            rcases List.mem_cons.mp hC with h1 | h1
            · exact Or.inl h1
            · rcases List.mem_cons.mp h1 with h2 | h2
              · exact Or.inr (Or.inl h2)
              · simp only [List.mem_singleton] at h2; exact Or.inr (Or.inr h2)
          rcases hC_or with rfl | rfl | rfl
          · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
              (List.mem_append_left _ (List.mem_map_of_mem (by simp [lowQualTests])))))
          · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
              (List.mem_append_left _ (List.mem_map_of_mem (by simp [lowQualTests])))))
          · exact helig _ (by simp [pairCellEligTests])
        · rcases List.mem_map.mp h2 with ⟨C, hC, rfl⟩
          have hC_or : C = PrefixTest.reject (bit1Test bd) ∨ C = bit2Test bd ∨ C = labelCellEligTest bd := by
            rcases List.mem_cons.mp hC with h1 | h1
            · exact Or.inl h1
            · rcases List.mem_cons.mp h1 with h2 | h2
              · exact Or.inr (Or.inl h2)
              · simp only [List.mem_singleton] at h2; exact Or.inr (Or.inr h2)
          rcases hC_or with rfl | rfl | rfl
          · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
              (List.mem_append_right _ (List.mem_map_of_mem (by simp [lowQualTests])))))
          · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
              (List.mem_append_right _ (List.mem_map_of_mem (by simp [lowQualTests])))))
          · exact helig _ (by simp [pairCellEligTests])
    refine ⟨?_, ?_⟩
    · intro ch qu hqu _ h0
      apply hφ_comp.1 ch qu.1 hqu.1 trivial
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact h0 φ.D_pos.wkUnit (List.Mem.head _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact h0 φ.D_neg.wkUnit (List.Mem.tail _ (List.Mem.head _))
        · exact hmap_qual (ch.col 0) qu.1
            (fun B hB => h0 B.wkUnit (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_left _ (List.mem_map_of_mem hB)))))
            (fun B hB => h0 B.wkUnit (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.mem_map_of_mem hB)))))
            G h2
    · intro ch qu hqu _ h0
      apply hφ_comp.2 ch qu.1 hqu.1 trivial
      intro G hG
      rcases List.mem_cons.mp hG with _heq_hd | h1
      · rw [_heq_hd]; exact h0 (PrefixTest.reject φ.D_pos.wkUnit) (List.Mem.head _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact h0 (PrefixTest.reject φ.D_neg.wkUnit) (List.Mem.tail _ (List.Mem.head _))
        · exact hmap_qual (ch.col 0) qu.1
            (fun B hB => h0 B.wkUnit (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_left _ (List.mem_map_of_mem hB)))))
            (fun B hB => h0 B.wkUnit (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.mem_map_of_mem hB)))))
            G h2
  have hH_low : ∀ G ∈ guardedLowPremises P, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_append.mp hG with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩
      exact Nat.le_trans (P.qual_rk A hA) bd.hH
    · rcases List.mem_map.mp h2 with ⟨B, hB, rfl⟩
      rcases List.mem_append.mp hB with h3 | h4 <;>
      · rcases List.mem_map.mp ‹_› with ⟨C, hC, rfl⟩
        have := PrefixTest.mem_rk_le_maxRank hC
        rw [maxRank_lowQual] at this
        dsimp [PrefixTest.wk, PrefixTest.snd, PrefixTest.contramap]
        have := bd.hH; omega
  have hH_E : ∀ G ∈ (pairCellEligTests bd P.sys).map PrefixTest.wkUnit, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_map.mp hG with ⟨A, hA, rfl⟩
    simp only [pairCellEligTests, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl <;> exact bd.hH
  -- Notice `mkUnboundCmd (E ++ [X])` has identical `mkCommand` list `(E ++ [X]).map wkUnit = E.map wkUnit ++ [X.wkUnit]`!
  have hlist_p : (pairCellEligTests bd P.sys ++ [φ.D_pos]).map PrefixTest.wkUnit =
      (pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [φ.D_pos.wkUnit] := List.map_append
  have hlist_n : (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]).map PrefixTest.wkUnit =
      (pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [(PrefixTest.reject φ.D_neg).wkUnit] :=
    List.map_append
  -- Note `(PrefixTest.reject φ.D_neg).wkUnit` and `PrefixTest.reject (φ.D_neg.wkUnit)` have identical `rk` and `holds`!
  have hsharp := signs_schema_one_sharp (guardedLowPremises P)
    ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit)
    φ.D_pos.wkUnit φ.D_neg.wkUnit (compBound φ.depth)
    hH_low hH_E
    (by dsimp [guardedPos, mkUnboundCmd] at hH_Bp; rwa [hlist_p] at hH_Bp)
    (by dsimp [guardedNeg, mkUnboundCmd] at hH_Bn; rw [hlist_n] at hH_Bn; exact hH_Bn)
    hcomp_unit
  -- Bridge `(PrefixTest.reject φ.D_neg).wkUnit` vs `PrefixTest.reject (φ.D_neg.wkUnit)` (definitionally equal `holds` and `rk`!):
  have hBp_eq : PrefixTest.reject (PrefixTest.mkCommand (P.sys.prod (LabelPairSys bd))
      (SlotSystem.unit bd) ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [φ.D_pos.wkUnit])) =
      guardedPos φ := by
    dsimp [guardedPos, mkUnboundCmd]; rw [hlist_p]
  have hBn_holds : ∀ q T,
      (PrefixTest.mkCommand (P.sys.prod (LabelPairSys bd)) (SlotSystem.unit bd)
        ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++ [PrefixTest.reject φ.D_neg.wkUnit])).holds q T ↔
      (guardedNeg φ).holds q T := by
    intro q T
    dsimp [guardedNeg, mkUnboundCmd]
    rw [hlist_n]
    have hrk_eq : PrefixTest.maxRank ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++
        [PrefixTest.reject φ.D_neg.wkUnit]) =
        PrefixTest.maxRank ((pairCellEligTests bd P.sys).map PrefixTest.wkUnit ++
        [(PrefixTest.reject φ.D_neg).wkUnit]) := rfl
    constructor <;> intro h J hJ hJT ⟨u, hu, hall⟩ <;> apply h J hJ hJT ⟨u, hu, ?_⟩ <;>
    · intro B hB
      rcases List.mem_append.mp hB with h1 | h2
      · exact hall B (List.mem_append_left _ h1)
      · simp only [List.mem_singleton] at h2; rw [h2]
        exact hall _ (List.mem_append_right _ (List.Mem.head _))
  rw [hBp_eq] at hsharp
  refine ⟨?_, ?_⟩
  · intro ch q hq _ h0
    apply hsharp.1 ch q hq trivial
    intro G hG
    rcases List.mem_cons.mp hG with _heq_hd | h1
    · rw [_heq_hd]; exact h0 (guardedPos φ) (List.Mem.head _)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact (hBn_holds q (ch.col 0)).mpr (h0 (guardedNeg φ) (List.Mem.tail _ (List.Mem.head _)))
      · exact h0 G (List.Mem.tail _ (List.Mem.tail _ h2))
  · intro ch q hq _ h0
    apply hsharp.2 ch q hq trivial
    intro G hG
    rcases List.mem_cons.mp hG with _heq_hd | h1
    · rw [_heq_hd]; exact h0 (PrefixTest.reject (guardedPos φ)) (List.Mem.head _)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · intro J hJ hJT hbad
        exact h0 (PrefixTest.reject (guardedNeg φ)) (List.Mem.tail _ (List.Mem.head _))
          J hJ hJT ((hBn_holds _ _).mp hbad)
      · exact h0 G (List.Mem.tail _ (List.Mem.tail _ h2))

/-- **`labels.tex` lines 178–180**:
    With `E` present (`pairCellEligTests`), `B^ε` conflicts with `D_φ^{-ε}` within `guardBound φ` edges
    (specifically `B^+, E, D^-` closes in `m + 2 ≤ m + 3` edges and `B^-, E, D^+` closes in `m + 1 ≤ m + 3` edges). -/
theorem guarded_clash_opposite_sign {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hH_Bp : 1 + (guardedPos φ).rk ≤ bd.H)
    (hH_Bn : 1 + (guardedNeg φ).rk ≤ bd.H) :
    PrefixTest.FinCloses (PrefixTest.ChainContext.trivial (P.sys.prod (LabelPairSys bd)))
      (guardedPos φ :: φ.D_neg :: (pairCellEligTests bd P.sys ++ guardedLowPremises P))
      (guardBound φ) ∧
    PrefixTest.FinCloses (PrefixTest.ChainContext.trivial (P.sys.prod (LabelPairSys bd)))
      (guardedNeg φ :: φ.D_pos :: (pairCellEligTests bd P.sys ++ guardedLowPremises P))
      (guardBound φ) := by
  let PU := P.prod (LabelPairParams bd)
  have hDp : 1 + φ.D_pos.rk ≤ bd.H := by
    have := PrefixTest.mem_rk_le_maxRank (A := φ.D_pos)
      (Δ := pairCellEligTests bd P.sys ++ [φ.D_pos]) (by simp)
    dsimp [guardedPos, PrefixTest.reject] at hH_Bp; rw [mkUnboundCmd_rk] at hH_Bp; omega
  have hDn : 1 + φ.D_neg.rk ≤ bd.H := by
    have hmem := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ.D_neg)
      (Δ := pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]) (by simp)
    have h1 : (guardedNeg φ).rk = 1 + PrefixTest.maxRank (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]) :=
      mkUnboundCmd_rk _
    have h2 : (PrefixTest.reject φ.D_neg).rk = 1 + φ.D_neg.rk := rfl
    omega
  have hφ_comp := lemma62_sign_dual φ hDp hDn
  have hmap_qual : ∀ (T : Nat → Nat) (q : PU.sys.Carrier),
      (∀ G ∈ pairCellEligTests bd P.sys ++ guardedLowPremises P, G.holds q T) →
      ∀ Q ∈ PU.qual, Q.holds q T := by
    intro T ⟨p, u1, u2⟩ hall Q hQ
    have hlow : ∀ G ∈ guardedLowPremises P, G.holds (p, (u1, u2)) T :=
      fun G hG => hall G (List.mem_append_right _ hG)
    have helig : ∀ E ∈ pairCellEligTests bd P.sys, E.holds (p, (u1, u2)) T :=
      fun E hE => hall E (List.mem_append_left _ hE)
    dsimp [PU, PreorderedParams.prod, LabelPairParams] at hQ
    rcases List.mem_append.mp hQ with hP | hU
    · rcases List.mem_map.mp hP with ⟨A, hA, rfl⟩
      exact hlow A.wk (List.mem_append_left _ (List.mem_map_of_mem hA))
    · rcases List.mem_map.mp hU with ⟨B, hB, rfl⟩
      rcases List.mem_append.mp hB with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨C, hC, rfl⟩
        simp only [fullQualTests, List.mem_cons,
          List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_append_left _ (List.mem_map_of_mem (by simp [lowQualTests])))))
        · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_append_left _ (List.mem_map_of_mem (by simp [lowQualTests])))))
        · exact helig _ (by simp [pairCellEligTests])
      · rcases List.mem_map.mp h2 with ⟨C, hC, rfl⟩
        simp only [fullQualTests, List.mem_cons,
          List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_append_right _ (List.mem_map_of_mem (by simp [lowQualTests])))))
        · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_append_right _ (List.mem_map_of_mem (by simp [lowQualTests])))))
        · exact helig _ (by simp [pairCellEligTests])
  have hH_all : ∀ G ∈ pairCellEligTests bd P.sys ++ guardedLowPremises P, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_append.mp hG with h0 | h1
    · simp only [pairCellEligTests, List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl <;> exact bd.hH
    · rcases List.mem_append.mp h1 with h2 | h3
      · rcases List.mem_map.mp h2 with ⟨A, hA, rfl⟩
        exact Nat.le_trans (P.qual_rk A hA) bd.hH
      · rcases List.mem_map.mp h3 with ⟨B, hB, rfl⟩
        rcases List.mem_append.mp hB with h4 | h5 <;>
        · rcases List.mem_map.mp ‹_› with ⟨C, hC, rfl⟩
          have := PrefixTest.mem_rk_le_maxRank hC
          rw [maxRank_lowQual] at this
          dsimp [PrefixTest.wk, PrefixTest.snd, PrefixTest.contramap]
          have := bd.hH; omega
  let m := compBound φ.depth
  refine ⟨?_, ?_⟩
  · -- `B^+ = K [E, D^+]` and `D^-` with `E`: `m + 2 ≤ m + 3` edges!
    refine PrefixTest.FinCloses.mono_edges (m := m + 2) ?_ (by dsimp [guardBound]; omega)
    have hKDp : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial PU.sys)
        (φ.D_neg :: (pairCellEligTests bd P.sys ++ guardedLowPremises P))
        (PrefixTest.reject φ.D_pos) (m + 1) := by
      apply PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial PU.sys)
        (φ.D_neg :: (pairCellEligTests bd P.sys ++ guardedLowPremises P)) φ.D_pos m
      · intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | hr
        · rw [_heq_hd]; omega
        · exact hH_all G hr
      · exact hDp
      · intro ch q hq _ h0 hpos0
        apply hφ_comp.1 ch q hq trivial
        intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | h1
        · rw [_heq_hd]; exact hpos0
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact h0 φ.D_neg (List.Mem.head _)
          · exact hmap_qual (ch.col 0) q (fun B hB => h0 B (List.Mem.tail _ hB)) G h2
    have hCmd_rk : 1 + PrefixTest.maxRank (pairCellEligTests bd P.sys ++ [φ.D_pos]) ≤ bd.H := by
      dsimp [guardedPos, PrefixTest.reject] at hH_Bp
      rw [mkUnboundCmd_rk] at hH_Bp; omega
    have hGenCmd : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial PU.sys)
        [PrefixTest.reject φ.D_pos]
        (mkUnboundCmd (pairCellEligTests bd P.sys ++ [φ.D_pos])) 1 := by
      apply unbound_compression (PrefixTest.ChainContext.trivial PU.sys)
        [PrefixTest.reject φ.D_pos] (pairCellEligTests bd P.sys ++ [φ.D_pos]) 0
      · intro G hG; simp only [List.mem_singleton] at hG; subst hG; exact hDp
      · exact hCmd_rk
      · intro ch0 q0 hq0 _ hKp0 hEDp0
        exact PrefixTest.reject_close_immediate φ.D_pos
          (ch0.avail_zero.isCol.take hDp) hq0
          (hKp0 _ (List.Mem.head _))
          (hEDp0 φ.D_pos (List.mem_append_right _ (by simp)))
    intro ch q hq _ hall
    let ch1 := ch.take (m' := m + 1) (by omega)
    let ch2 := ch.drop (m + 1) 1 (by omega)
    have hKDp_m1 := hKDp ch1 q hq trivial (fun G hG => hall G (List.Mem.tail _ hG))
    have hm1_avail := ch.avail_at (by omega : m + 1 ≤ m + 2)
    have hq_m1 := PU.sys.extParam_valid hq (ch.time_le (Nat.zero_le _) (by omega))
      (hm1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))
    have hCmd_m2 := hGenCmd ch2 _ hq_m1 trivial (fun G hG => by
      simp only [List.mem_singleton] at hG; subst hG; exact hKDp_m1)
    have hm2_avail := ch.avail_at (Nat.le_refl (m + 2))
    have hcol2 : ch2.col 1 = ch.col (m + 2) := by
      show ch.col ((m + 1) + 1) = ch.col (m + 2); rfl
    have hcol0 : ch2.col 0 = ch.col (m + 1) := rfl
    rw [hcol0, hcol2, PU.sys.extParam_trans hq (ch.time_le (Nat.zero_le _) (by omega))
      (ch.time_le (by omega) (Nat.le_refl _))
      (hm2_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))] at hCmd_m2
    have hBp_m2 := PrefixTest.pass_chain (guardedPos φ) ch (by omega) hq
      (hall (guardedPos φ) (List.Mem.head _))
    exact PrefixTest.reject_close_immediate
      (mkUnboundCmd (pairCellEligTests bd P.sys ++ [φ.D_pos]))
      (hm2_avail.isCol.take (by dsimp [guardedPos, PrefixTest.reject] at hH_Bp; omega))
      (PU.sys.extParam_valid hq (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hm2_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hBp_m2 hCmd_m2
  · -- `B^- = [E, K D^-]` and `D^+` with `E`: `m + 1 ≤ m + 3` edges!
    refine PrefixTest.FinCloses.mono_edges (m := m + 1) ?_ (by dsimp [guardBound]; omega)
    have hKDn : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial PU.sys)
        (φ.D_pos :: (pairCellEligTests bd P.sys ++ guardedLowPremises P))
        (PrefixTest.reject φ.D_neg) (m + 1) := by
      apply PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial PU.sys)
        (φ.D_pos :: (pairCellEligTests bd P.sys ++ guardedLowPremises P)) φ.D_neg m
      · intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | hr
        · rw [_heq_hd]; omega
        · exact hH_all G hr
      · exact hDn
      · intro ch q hq _ h0 hneg0
        apply hφ_comp.1 ch q hq trivial
        intro G hG
        rcases List.mem_cons.mp hG with _heq_hd | h1
        · rw [_heq_hd]; exact h0 φ.D_pos (List.Mem.head _)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hneg0
          · exact hmap_qual (ch.col 0) q (fun B hB => h0 B (List.Mem.tail _ hB)) G h2
    intro ch q hq _ hall
    have hKDn_end := hKDn ch q hq trivial (fun G hG => hall G (List.Mem.tail _ hG))
    have hBn_end := PrefixTest.pass_chain (guardedNeg φ) ch (by omega) hq
      (hall (guardedNeg φ) (List.Mem.head _))
    have hm1_avail := ch.avail_at (Nat.le_refl (m + 1))
    exact unbound_close_immediate (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg])
      (hm1_avail.isCol.take (by dsimp [guardedNeg] at hH_Bn; rw [mkUnboundCmd_rk] at hH_Bn; omega))
      (PU.sys.extParam_valid hq (ch.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hm1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hBn_end
      (fun B hB => by
        rcases List.mem_append.mp hB with h1 | h2
        · exact PrefixTest.pass_chain B ch (hH_all B (List.mem_append_left _ h1)) hq
            (hall B (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ h1))))
        · simp only [List.mem_singleton] at h2; subst h2
          exact hKDn_end)

/-! ### `(2g + 2)`-Edge Upward Step & 6-Step Alternating Chain `(6.4)` (`N = 6(2g + 2)`) -/

/-- Parameter system `(vec p, (u, v))` for two pairs `u, v` compared under `PairLe`. -/
abbrev TwoPairSys {s : Nat} {R : RowSystem s} (bd : BaseData R) (P : SlotSystem bd) :
    SlotSystem bd :=
  P.prod ((LabelPairSys bd).prod (LabelPairSys bd))

/-- Covariant `ChainContext` carrying `u ≼ v` along available chains. -/
def pairLeContext {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : SlotSystem bd) : PrefixTest.ChainContext (TwoPairSys bd P) where
  Ok ch q := PairLe bd (ch.col 0 0) q.2.1 q.2.2
  take := by intro _ _ _ _ _ h; exact h
  act {m} ch {_ L} hL _hnsat hq hle := by
    have h0_le : ch.col 0 0 ≤ ch.col m bd.H := by
      have h1 := ch.avail_zero.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h2 : ch.col 0 bd.H ≤ ch.col m bd.H := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact Nat.le_refl _
        · have he := ch.edge_between hpos (Nat.le_refl m)
          have := he.2.2.1
          have := he.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
          omega
      omega
    have hL0 : R.act L (ch.col 0 0) < s := by
      have hm := R.act_mono L h0_le (by have := (ch.avail_at (Nat.le_refl m)).isCol.2; omega)
      omega
    exact PairLe.slot hq.2.1 hq.2.2 hle hL (Nat.le_refl _) hL0

/-- Immediate (`0`-edge) downward step (`labels.tex` lines 182–183):
    For `u ≼ v` and any monotone guarded sign `B` (`B^+` or `B^-`),
    `K B(p, v; T) → K B(p, u; T)` at the same column `T`. -/
theorem reject_guarded_down {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {B : PrefixTest (P.sys.prod (LabelPairSys bd))}
    (hB_mono : IsParamMono (P := P.prod (LabelPairParams bd)) B)
    {T : Nat → Nat} (hpre : IsPrefix s (1 + B.rk) T)
    {p : P.sys.Carrier} {u v : Label s R × Label s R}
    (hp : P.sys.ValidAt (T 0) p)
    (hu : (LabelPairSys bd).ValidAt (T 0) u)
    (hv : (LabelPairSys bd).ValidAt (T 0) v)
    (hle : PairLe bd (T 0) u v)
    (hKBv : (PrefixTest.reject B).holds (p, v) T) :
    (PrefixTest.reject B).holds (p, u) T :=
  reject_anti_of_mono (P := P.prod (LabelPairParams bd)) hB_mono hpre
    (p₁ := (p, u)) (p₂ := (p, v)) ⟨hp, hu⟩ ⟨hp, hv⟩ ⟨P.le_refl hp, hle⟩ hKBv

/-- **`labels.tex` lines 184–188**:
    Upward step for low-qualified pairs `u ≼ v`: given any monotone complementary pair `(B, B')`
    with bound `g` on `guardedLowPremises P`, `K B(p, u)` implies `K B(p, v)` in at most `2 * g + 2` edges! -/
theorem reject_guarded_up {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd}
    (B B' : PrefixTest (P.sys.prod (LabelPairSys bd))) (g : Nat)
    (_hB_mono : IsParamMono (P := P.prod (LabelPairParams bd)) B)
    (hB'_mono : IsParamMono (P := P.prod (LabelPairParams bd)) B')
    (hH_KB : 1 + B.rk ≤ bd.H) (hH_KB' : 1 + B'.rk ≤ bd.H)
    (hcomp : Complementary (guardedLowPremises P) B B' g) :
    let projU : (TwoPairSys bd P.sys).Carrier → (P.sys.prod (LabelPairSys bd)).Carrier :=
      fun q => (q.1, q.2.1)
    let projV : (TwoPairSys bd P.sys).Carrier → (P.sys.prod (LabelPairSys bd)).Carrier :=
      fun q => (q.1, q.2.2)
    let liftU := fun (A : PrefixTest (P.sys.prod (LabelPairSys bd))) =>
      A.contramap projU (fun h => ⟨h.1, h.2.1⟩) (fun _ _ _ _ => rfl)
    let liftV := fun (A : PrefixTest (P.sys.prod (LabelPairSys bd))) =>
      A.contramap projV (fun h => ⟨h.1, h.2.2⟩) (fun _ _ _ _ => rfl)
    PrefixTest.FinConseq (pairLeContext P.sys)
      (liftU (PrefixTest.reject B) ::
        ((guardedLowPremises P).map liftU ++ (guardedLowPremises P).map liftV))
      (liftV (PrefixTest.reject B))
      (2 * g + 2) := by
  intro projU projV liftU liftV
  have hH_low : ∀ G ∈ guardedLowPremises P, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_append.mp hG with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩
      exact Nat.le_trans (P.qual_rk A hA) bd.hH
    · rcases List.mem_map.mp h2 with ⟨C, hC, rfl⟩
      rcases List.mem_append.mp hC with h3 | h4 <;>
      · rcases List.mem_map.mp ‹_› with ⟨D, hD, rfl⟩
        have := PrefixTest.mem_rk_le_maxRank hD
        rw [maxRank_lowQual] at this
        dsimp [PrefixTest.wk, PrefixTest.snd, PrefixTest.contramap]
        have := bd.hH; omega
  let Γ_all : List (PrefixTest (TwoPairSys bd P.sys)) :=
    liftU (PrefixTest.reject B) ::
      ((guardedLowPremises P).map liftU ++ (guardedLowPremises P).map liftV)
  have hH_Γ : ∀ G ∈ Γ_all, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_cons.mp hG with _heq_hd | hr
    · rw [_heq_hd]; exact hH_KB
    · rcases List.mem_append.mp hr with h1 | h2 <;>
      · rcases List.mem_map.mp ‹_› with ⟨A, hA, rfl⟩
        exact hH_low A hA
  -- Notice `liftV (PrefixTest.reject B)` has identical `holds` and `rk` to `PrefixTest.reject (liftV B)`!
  have hGen : PrefixTest.FinConseq (pairLeContext P.sys) Γ_all
      (PrefixTest.reject (liftV B)) ((2 * g + 1) + 1) := by
    apply PrefixTest.lemma53_compression_reject (pairLeContext P.sys) Γ_all (liftV B) (2 * g + 1)
      hH_Γ hH_KB
    intro ch q hq hle hΓ0 hBv0
    -- Split `2 * g + 1` into `ch1` (`g + 1` edges) and `ch2` (`g` edges):
    let ch1 := ch.take (m' := g + 1) (by omega)
    let ch2 := ch.drop (g + 1) g (by omega)
    let chV : AvailChain bd (g + 1) := ch1
    -- Compress `B(p, v), B'(p, v)` along `ch1` (`g + 1` edges) to obtain `K B'(p, v)` at `ch.col (g + 1)`!
    have hKB'_v : (PrefixTest.reject B').holds
        ((P.sys.prod (LabelPairSys bd)).extParam (ch.col 0 0) (q.1, q.2.2) (ch.col (g + 1) 0))
        (ch.col (g + 1)) := by
      apply PrefixTest.lemma53_compression_reject
        (PrefixTest.ChainContext.trivial (P.sys.prod (LabelPairSys bd)))
        (B :: guardedLowPremises P) B' g
        (fun G hG => by
          rcases List.mem_cons.mp hG with _heq_hd | hr
          · rw [_heq_hd]; omega
          · exact hH_low G hr)
        hH_KB'
        (fun ch0 pv hpv _ h0 hb'0 => hcomp.1 ch0 pv hpv trivial (fun G hG => by
          rcases List.mem_cons.mp hG with _heq_hd | h1
          · rw [_heq_hd]; exact h0 B (List.Mem.head _)
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hb'0
            · exact h0 G (List.Mem.tail _ h2)))
        chV (q.1, q.2.2) ⟨hq.1, hq.2.2⟩ trivial
        (fun G hG => by
          rcases List.mem_cons.mp hG with _heq_hd | hr
          · rw [_heq_hd]; exact hBv0
          · exact hΓ0 (liftV G) (List.Mem.tail _ (List.mem_append_right _ (List.mem_map_of_mem hr))))
    -- At `ch.col (g + 1)`, `u|_{T^{g+1}_0} ≼ v|_{T^{g+1}_0}`, so `K B'(p, v)` implies `K B'(p, u)` IMMEDIATELY!
    have hg1_avail := ch.avail_at (by omega : g + 1 ≤ 2 * g + 1)
    have h0g1 := ch.time_le (Nat.zero_le _) (by omega : g + 1 ≤ 2 * g + 1)
    have hT0s := hg1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H)
    have hts : ch.col 0 0 < s := (P.sys.valid_time_bounds hq.1).2
    have hle_g1 : PairLe bd (ch.col (g + 1) 0)
        ((LabelPairSys bd).extParam (ch.col 0 0) q.2.1 (ch.col (g + 1) 0))
        ((LabelPairSys bd).extParam (ch.col 0 0) q.2.2 (ch.col (g + 1) 0)) :=
      PairLe.slot hq.2.1 hq.2.2 hle (InAct.id bd)
        (by rw [R.act_id _ (by omega)]; exact h0g1) hT0s
    have hKB'_u : (PrefixTest.reject B').holds
        ((P.sys.prod (LabelPairSys bd)).extParam (ch.col 0 0) (q.1, q.2.1) (ch.col (g + 1) 0))
        (ch.col (g + 1)) :=
      reject_guarded_down hB'_mono (hg1_avail.isCol.take hH_KB')
        (P.sys.extParam_valid hq.1 h0g1 hT0s)
        ((LabelPairSys bd).extParam_valid hq.2.1 h0g1 hT0s)
        ((LabelPairSys bd).extParam_valid hq.2.2 h0g1 hT0s)
        hle_g1 hKB'_v
    have hKB_u : (PrefixTest.reject B).holds
        ((P.sys.prod (LabelPairSys bd)).extParam (ch.col 0 0) (q.1, q.2.1) (ch.col (g + 1) 0))
        (ch.col (g + 1)) :=
      PrefixTest.pass_chain (PrefixTest.reject B) ch1 hH_KB ⟨hq.1, hq.2.1⟩
        (hΓ0 (liftU (PrefixTest.reject B)) (List.Mem.head _))
    -- Close `K B(p, u), K B'(p, u)` along `ch2` (`g` remaining edges)!
    apply hcomp.2 ch2
      ((P.sys.prod (LabelPairSys bd)).extParam (ch.col 0 0) (q.1, q.2.1) (ch.col (g + 1) 0))
      ((P.sys.prod (LabelPairSys bd)).extParam_valid ⟨hq.1, hq.2.1⟩ h0g1 hT0s)
      trivial
    intro G hG
    rcases List.mem_cons.mp hG with _heq_hd | h1
    · rw [_heq_hd]; exact hKB_u
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hKB'_u
      · exact PrefixTest.pass_chain G ch1 (hH_low G h2) ⟨hq.1, hq.2.1⟩
          (hΓ0 (liftU G) (List.Mem.tail _ (List.mem_append_left _ (List.mem_map_of_mem h2))))
  intro ch q hq hle hΓ
  have h1 := hGen ch q hq hle hΓ
  exact h1

/-- 6-step alternating comparison chain `(6.4)` (`\eqref{cost}`, `labels.tex` lines 190–192):
    `u_0 ≼ u_1 ≽ u_2 ≼ u_3 ≽ u_4 ≼ u_5 ≽ u_6`. -/
def CostChain6 {s : Nat} {R : RowSystem s} (bd : BaseData R) (t : Nat)
    (u0 u1 u2 u3 u4 u5 u6 : Label s R × Label s R) : Prop :=
  PairLe bd t u0 u1 ∧ PairLe bd t u2 u1 ∧
  PairLe bd t u2 u3 ∧ PairLe bd t u4 u3 ∧
  PairLe bd t u4 u5 ∧ PairLe bd t u6 u5

/-- Uniform edge bound `N = 6(2g + 2)` for `(6.4)` (`labels.tex` line 194). -/
def zigzagBound (g : Nat) : Nat :=
  6 * (2 * g + 2)

/-- **`labels.tex` lines 188–195 (`\eqref{cost}` closure)**:
    If `(u_0, u_1, u_2, u_3, u_4, u_5, u_6)` form the 6-step alternating chain `(6.4)`,
    `u_1, ..., u_6` are low-qualified (notice `u_0` does not even need low qualification!),
    and `vec p` satisfies `P.qual`, then `B^ε(vec p, u_0)` and `K B^ε(vec p, u_6)` close
    within `N = 6 * (2 * g + 2)` edges (in fact in `3 * (2 * g + 2) ≤ 6 * (2 * g + 2)` edges!). -/
theorem costChain6_closes {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd}
    (B B' : PrefixTest (P.sys.prod (LabelPairSys bd))) (g : Nat)
    (hB_mono : IsParamMono (P := P.prod (LabelPairParams bd)) B)
    (hB'_mono : IsParamMono (P := P.prod (LabelPairParams bd)) B')
    (hH_KB : 1 + B.rk ≤ bd.H) (hH_KB' : 1 + B'.rk ≤ bd.H)
    (hcomp : Complementary (guardedLowPremises P) B B' g)
    (ch : AvailChain bd (zigzagBound g))
    (p : P.sys.Carrier)
    (u0 u1 u2 u3 u4 u5 u6 : Label s R × Label s R)
    (hp : P.sys.ValidAt (ch.col 0 0) p)
    (hu0 : (LabelPairSys bd).ValidAt (ch.col 0 0) u0)
    (hu1 : (LabelPairSys bd).ValidAt (ch.col 0 0) u1)
    (hu2 : (LabelPairSys bd).ValidAt (ch.col 0 0) u2)
    (hu3 : (LabelPairSys bd).ValidAt (ch.col 0 0) u3)
    (hu4 : (LabelPairSys bd).ValidAt (ch.col 0 0) u4)
    (hu5 : (LabelPairSys bd).ValidAt (ch.col 0 0) u5)
    (hu6 : (LabelPairSys bd).ValidAt (ch.col 0 0) u6)
    (hchain : CostChain6 bd (ch.col 0 0) u0 u1 u2 u3 u4 u5 u6)
    (hqualP : ∀ Q ∈ P.qual, Q.holds p (ch.col 0))
    (hH1 : ∀ H ∈ pairLowQualTests bd, H.holds u1 (ch.col 0))
    (hH2 : ∀ H ∈ pairLowQualTests bd, H.holds u2 (ch.col 0))
    (hH3 : ∀ H ∈ pairLowQualTests bd, H.holds u3 (ch.col 0))
    (hH4 : ∀ H ∈ pairLowQualTests bd, H.holds u4 (ch.col 0))
    (hH5 : ∀ H ∈ pairLowQualTests bd, H.holds u5 (ch.col 0))
    (hH6 : ∀ H ∈ pairLowQualTests bd, H.holds u6 (ch.col 0))
    (hBu0 : B.holds (p, u0) (ch.col 0))
    (hKBu6 : (PrefixTest.reject B).holds (p, u6) (ch.col 0)) : False := by
  let stepLen := 2 * g + 2
  have hup := reject_guarded_up B B' g hB_mono hB'_mono hH_KB hH_KB' hcomp
  have hH_Q : ∀ Q ∈ P.qual, Q.rk ≤ bd.H := fun Q hQ => Nat.le_trans (P.qual_rk Q hQ) bd.hH
  have hH_L : ∀ H ∈ pairLowQualTests bd, H.rk ≤ bd.H := by
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨D, hD, hHD⟩
      rw [← hHD]
      have := PrefixTest.mem_rk_le_maxRank hD
      rw [maxRank_lowQual] at this
      have hr : (D.wk (Z := LabelSlotSystem bd)).rk = D.rk := rfl
      have := bd.hH; omega
    · rcases List.mem_map.mp h2 with ⟨D, hD, hHD⟩
      rw [← hHD]
      have := PrefixTest.mem_rk_le_maxRank hD
      rw [maxRank_lowQual] at this
      have hr : (D.snd (P := LabelSlotSystem bd)).rk = D.rk := rfl
      have := bd.hH; omega
  -- Helper applying one `(u_lo ≼ u_hi)` upward step across a segment `seg : AvailChain bd stepLen`!
  have one_up : ∀ (seg : AvailChain bd stepLen) (p_s : P.sys.Carrier)
      (ua ub : Label s R × Label s R),
      P.sys.ValidAt (seg.col 0 0) p_s →
      (LabelPairSys bd).ValidAt (seg.col 0 0) ua →
      (LabelPairSys bd).ValidAt (seg.col 0 0) ub →
      PairLe bd (seg.col 0 0) ua ub →
      (∀ Q ∈ P.qual, Q.holds p_s (seg.col 0)) →
      (∀ H ∈ pairLowQualTests bd, H.holds ua (seg.col 0)) →
      (∀ H ∈ pairLowQualTests bd, H.holds ub (seg.col 0)) →
      (PrefixTest.reject B).holds (p_s, ua) (seg.col 0) →
      (PrefixTest.reject B).holds
        (P.sys.extParam (seg.col 0 0) p_s (seg.col stepLen 0),
         (LabelPairSys bd).extParam (seg.col 0 0) ub (seg.col stepLen 0))
        (seg.col stepLen) := by
    intro seg p_s ua ub hp_s hua hub hle_ab hQ_s hHa hHb hKBa
    exact hup seg (p_s, (ua, ub)) ⟨hp_s, hua, hub⟩ hle_ab (fun G hG => by
      rcases List.mem_cons.mp hG with _heq_hd | hr
      · rw [_heq_hd]; exact hKBa
      · rcases List.mem_append.mp hr with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩
          rcases List.mem_append.mp hA with h3 | h4
          · rcases List.mem_map.mp h3 with ⟨Q, hQ, rfl⟩; exact hQ_s Q hQ
          · rcases List.mem_map.mp h4 with ⟨H, hH, rfl⟩; exact hHa H hH
        · rcases List.mem_map.mp h2 with ⟨A, hA, rfl⟩
          rcases List.mem_append.mp hA with h3 | h4
          · rcases List.mem_map.mp h3 with ⟨Q, hQ, rfl⟩; exact hQ_s Q hQ
          · rcases List.mem_map.mp h4 with ⟨H, hH, rfl⟩; exact hHb H hH)
  -- Three segments of length `stepLen = 2g + 2` (total `3 * stepLen ≤ 6 * stepLen`):
  let seg1 := ch.take (m' := stepLen) (by dsimp [zigzagBound]; omega)
  let seg2 := ch.drop stepLen stepLen (by dsimp [zigzagBound]; omega)
  let seg3 := ch.drop (2 * stepLen) stepLen (by dsimp [zigzagBound]; omega)
  let t0 := ch.col 0 0
  let t1 := ch.col stepLen 0
  let t2 := ch.col (2 * stepLen) 0
  let t3 := ch.col (3 * stepLen) 0
  have hts0 : t0 < s := (P.sys.valid_time_bounds hp).2
  have hav1 := ch.avail_at (by dsimp [zigzagBound]; omega : stepLen ≤ zigzagBound g)
  have hav2 := ch.avail_at (by dsimp [zigzagBound]; omega : 2 * stepLen ≤ zigzagBound g)
  have hav3 := ch.avail_at (by dsimp [zigzagBound]; omega : 3 * stepLen ≤ zigzagBound g)
  have h01 := ch.time_le (Nat.zero_le _) (by dsimp [zigzagBound]; omega : stepLen ≤ zigzagBound g)
  have h02 := ch.time_le (Nat.zero_le _) (by dsimp [zigzagBound]; omega : 2 * stepLen ≤ zigzagBound g)
  have h03 := ch.time_le (Nat.zero_le _) (by dsimp [zigzagBound]; omega : 3 * stepLen ≤ zigzagBound g)
  have h12 := ch.time_le (i := stepLen) (j := 2 * stepLen) (by omega) (by dsimp [zigzagBound]; omega)
  have h23 := ch.time_le (i := 2 * stepLen) (j := 3 * stepLen) (by omega) (by dsimp [zigzagBound]; omega)
  have hs1 := hav1.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hs2 := hav2.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hs3 := hav3.isCol.entry_lt_sat (Nat.zero_le bd.H)
  -- Segment 1 (`0 → stepLen`): `u6 ≼ u5` gives `K B(u5)` at `t1`, then `u4 ≼ u5` gives `K B(u4)` at `t1`!
  have hKBu5_1 := one_up seg1 p u6 u5 hp hu6 hu5 hchain.2.2.2.2.2 hqualP hH6 hH5 hKBu6
  have hle45_1 : PairLe bd t1 ((LabelPairSys bd).extParam t0 u4 t1)
      ((LabelPairSys bd).extParam t0 u5 t1) :=
    PairLe.slot hu4 hu5 hchain.2.2.2.2.1 (InAct.id bd) (by rw [R.act_id t0 (by omega)]; exact h01) hs1
  have hKBu4_1 := reject_guarded_down hB_mono (hav1.isCol.take hH_KB)
    (P.sys.extParam_valid hp h01 hs1)
    ((LabelPairSys bd).extParam_valid hu4 h01 hs1)
    ((LabelPairSys bd).extParam_valid hu5 h01 hs1)
    hle45_1 hKBu5_1
  -- Segment 2 (`stepLen → 2 * stepLen`): `u4 ≼ u3` gives `K B(u3)` at `t2`, then `u2 ≼ u3` gives `K B(u2)` at `t2`!
  have hseg2_end : seg2.col stepLen = ch.col (2 * stepLen) := by
    show ch.col (stepLen + stepLen) = ch.col (2 * stepLen)
    exact congrArg ch.col (by omega)
  have hseg2_end0 : seg2.col stepLen 0 = t2 := by rw [hseg2_end]
  have hle43_1 : PairLe bd t1 ((LabelPairSys bd).extParam t0 u4 t1)
      ((LabelPairSys bd).extParam t0 u3 t1) :=
    PairLe.slot hu4 hu3 hchain.2.2.2.1 (InAct.id bd) (by rw [R.act_id t0 (by omega)]; exact h01) hs1
  have hKBu3_2_raw := one_up seg2
    (P.sys.extParam t0 p t1)
    ((LabelPairSys bd).extParam t0 u4 t1)
    ((LabelPairSys bd).extParam t0 u3 t1)
    (P.sys.extParam_valid hp h01 hs1)
    ((LabelPairSys bd).extParam_valid hu4 h01 hs1)
    ((LabelPairSys bd).extParam_valid hu3 h01 hs1)
    hle43_1
    (fun Q hQ => PrefixTest.pass_chain Q seg1 (hH_Q Q hQ) hp (hqualP Q hQ))
    (fun H hH => PrefixTest.pass_chain H seg1 (hH_L H hH) hu4 (hH4 H hH))
    (fun H hH => PrefixTest.pass_chain H seg1 (hH_L H hH) hu3 (hH3 H hH))
    hKBu4_1
  have hKBu3_2 : (PrefixTest.reject B).holds
      (P.sys.extParam t0 p t2, (LabelPairSys bd).extParam t0 u3 t2) (ch.col (2 * stepLen)) := by
    change (PrefixTest.reject B).holds
      (P.sys.extParam t1 (P.sys.extParam t0 p t1) (seg2.col stepLen 0),
       (LabelPairSys bd).extParam t1 ((LabelPairSys bd).extParam t0 u3 t1) (seg2.col stepLen 0))
      (seg2.col stepLen) at hKBu3_2_raw
    rw [hseg2_end0, hseg2_end, P.sys.extParam_trans hp h01 h12 hs2,
      (LabelPairSys bd).extParam_trans hu3 h01 h12 hs2] at hKBu3_2_raw
    exact hKBu3_2_raw
  have hle23_2 : PairLe bd t2 ((LabelPairSys bd).extParam t0 u2 t2)
      ((LabelPairSys bd).extParam t0 u3 t2) :=
    PairLe.slot hu2 hu3 hchain.2.2.1 (InAct.id bd) (by rw [R.act_id t0 (by omega)]; exact h02) hs2
  have hKBu2_2 := reject_guarded_down hB_mono (hav2.isCol.take hH_KB)
    (P.sys.extParam_valid hp h02 hs2)
    ((LabelPairSys bd).extParam_valid hu2 h02 hs2)
    ((LabelPairSys bd).extParam_valid hu3 h02 hs2)
    hle23_2 hKBu3_2
  -- Segment 3 (`2 * stepLen → 3 * stepLen`): `u2 ≼ u1` gives `K B(u1)` at `t3`, then `u0 ≼ u1` gives `K B(u0)` at `t3`!
  let ch02 := ch.take (m' := 2 * stepLen) (by dsimp [zigzagBound]; omega)
  let ch03 := ch.take (m' := 3 * stepLen) (by dsimp [zigzagBound]; omega)
  have hseg3_end : seg3.col stepLen = ch.col (3 * stepLen) := by
    show ch.col (2 * stepLen + stepLen) = ch.col (3 * stepLen)
    exact congrArg ch.col (by omega)
  have hseg3_end0 : seg3.col stepLen 0 = t3 := by rw [hseg3_end]
  have hle21_2 : PairLe bd t2 ((LabelPairSys bd).extParam t0 u2 t2)
      ((LabelPairSys bd).extParam t0 u1 t2) :=
    PairLe.slot hu2 hu1 hchain.2.1 (InAct.id bd) (by rw [R.act_id t0 (by omega)]; exact h02) hs2
  have hKBu1_3_raw := one_up seg3
    (P.sys.extParam t0 p t2)
    ((LabelPairSys bd).extParam t0 u2 t2)
    ((LabelPairSys bd).extParam t0 u1 t2)
    (P.sys.extParam_valid hp h02 hs2)
    ((LabelPairSys bd).extParam_valid hu2 h02 hs2)
    ((LabelPairSys bd).extParam_valid hu1 h02 hs2)
    hle21_2
    (fun Q hQ => PrefixTest.pass_chain Q ch02 (hH_Q Q hQ) hp (hqualP Q hQ))
    (fun H hH => PrefixTest.pass_chain H ch02 (hH_L H hH) hu2 (hH2 H hH))
    (fun H hH => PrefixTest.pass_chain H ch02 (hH_L H hH) hu1 (hH1 H hH))
    hKBu2_2
  have hKBu1_3 : (PrefixTest.reject B).holds
      (P.sys.extParam t0 p t3, (LabelPairSys bd).extParam t0 u1 t3) (ch.col (3 * stepLen)) := by
    change (PrefixTest.reject B).holds
      (P.sys.extParam t2 (P.sys.extParam t0 p t2) (seg3.col stepLen 0),
       (LabelPairSys bd).extParam t2 ((LabelPairSys bd).extParam t0 u1 t2) (seg3.col stepLen 0))
      (seg3.col stepLen) at hKBu1_3_raw
    rw [hseg3_end0, hseg3_end, P.sys.extParam_trans hp h02 h23 hs3,
      (LabelPairSys bd).extParam_trans hu1 h02 h23 hs3] at hKBu1_3_raw
    exact hKBu1_3_raw
  have hle01_3 : PairLe bd t3 ((LabelPairSys bd).extParam t0 u0 t3)
      ((LabelPairSys bd).extParam t0 u1 t3) :=
    PairLe.slot hu0 hu1 hchain.1 (InAct.id bd) (by rw [R.act_id t0 (by omega)]; exact h03) hs3
  have hKBu0_3 := reject_guarded_down hB_mono (hav3.isCol.take hH_KB)
    (P.sys.extParam_valid hp h03 hs3)
    ((LabelPairSys bd).extParam_valid hu0 h03 hs3)
    ((LabelPairSys bd).extParam_valid hu1 h03 hs3)
    hle01_3 hKBu1_3
  have hBu0_3 := PrefixTest.pass_chain B ch03 (by omega) (p := (p, u0)) ⟨hp, hu0⟩ hBu0
  exact PrefixTest.reject_close_immediate B
    (hav3.isCol.take hH_KB)
    (p := (P.sys.prod (LabelPairSys bd)).extParam t0 (p, u0) t3)
    ((P.sys.prod (LabelPairSys bd)).extParam_valid (X := (p, u0)) ⟨hp, hu0⟩ h03 hs3)
    hKBu0_3 hBu0_3

end LaverPrefixReading
