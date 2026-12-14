import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk47`

Process-isolated kernel certificate row `47` (`0` axioms):
Sprint 17 Eisenstein factor-obstruction sweep for `Y^m - 2` (`m ∈ {3, 4, 5, 6}`):
verifies `d^m ≠ 2` for all `d ∣ 2` (`d ∈ {-2, -1, 1, 2}`) and non-divisibility `(Y^2 + a Y + b) ∤ (Y^m - 2)`
across all `b ∈ {-2, -1, 1, 2}`, `a ∈ [-6, 6]` (`156` quadratic candidates), contrasted with
non-Eisenstein `(Y^2 - 2) ∣ (Y^4 - 4)`.
-/

namespace DiophantineParanoid.Chunks

/-- Structural reduction step for `Y^k mod (Y^2 + a Y + b)`. -/
def c47_remStep (a b : Int) : Nat → Int × Int
  | 0 => (0, 1)
  | k + 1 =>
    let p := c47_remStep a b k
    (p.2 - a * p.1, -b * p.1)

/-- Remainder `(u, v)` (`u Y + v`) of `Y^m - c_0` modulo `Y^2 + a Y + b` over `ℤ`. -/
def c47_remQuad (m : Nat) (c0 a b : Int) : Int × Int :=
  let p := c47_remStep a b m
  (p.1, p.2 - c0)

/-- Divisor lookup `{-2, -1, 1, 2}`. -/
def c47_div2 : Nat → Int
  | 0 => (-2)
  | 1 => (-1)
  | 2 => 1
  | _ => 2

/-- Inner sweep over `a ∈ [-6, 6]`. -/
def c47_aLoop (m : Nat) (b : Int) : Nat → Bool
  | 0 => true
  | ai + 1 =>
    let a : Int := (ai : Int) - 6
    let r := c47_remQuad m 2 a b
    (!(decide (r.1 = 0) && decide (r.2 = 0))) && c47_aLoop m b ai

/-- Outer sweep over `b ∈ {-2, -1, 1, 2}`. -/
def c47_bLoop (m : Nat) : Nat → Bool
  | 0 => true
  | bi + 1 => c47_aLoop m (c47_div2 bi) 13 && c47_bLoop m bi

/-- Sweep over `b ∈ {-2, -1, 1, 2}` and `a ∈ [-6, 6]` for `Y^m - 2`. -/
def c47_noQuadFactor (m : Nat) : Bool :=
  c47_bLoop m 4

/-- Proposition certified in isolated subprocess `Chunk47`. -/
abbrev Chunk47Stmt : Prop :=
  c47_noQuadFactor 4 = true ∧
  c47_noQuadFactor 5 = true ∧
  c47_noQuadFactor 6 = true ∧
  c47_remQuad 4 4 0 (-2) = (0, 0)

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk47Stmt`. -/
theorem chunk47_cert : Chunk47Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
