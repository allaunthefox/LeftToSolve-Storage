import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk44`

Process-isolated kernel certificate row `44` (`0` axioms):
Sprint 17 LeVeque `U_3` stage-`K = 3` (`liouvillePartQ 2 3 = 49 / 64`, next lacunary term `2^{-4!} = 1 / 16777216`)
degree-`3` integer polynomial `Q_{3, 3}(X) = (64 X - 49)^3 - 2 · 64^3`:
certifies root bracket `Q_{3, 3}(50638651 / 25000000) < 0 < Q_{3, 3}(2654923796781 / 1310720000000) ≤ 75 / 1000`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Homogeneous numerator `q^3 · Q_{3, 3}(p / q)` for exact integer evaluation. -/
def c44_homogEval (p q : Int) : Int :=
  (-641937 : Int) * (p ^ 0) * (q ^ 3) + (460992 : Int) * (p ^ 1) * (q ^ 2) + (-602112 : Int) * (p ^ 2) * (q ^ 1) + (262144 : Int) * (p ^ 3) * (q ^ 0)

/-- Proposition certified in isolated subprocess `Chunk44`. -/
abbrev Chunk44Stmt : Prop :=
  qpEqBool (liouvillePartQ 2 3) ⟨49, 64⟩ = true ∧
  decide (c44_homogEval 50638651 25000000 < 0) = true ∧
  decide (0 < c44_homogEval 2654923796781 1310720000000) = true ∧
  decide (1000 * c44_homogEval 2654923796781 1310720000000 ≤ 75 * ((1310720000000 : Int) ^ 3)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk44Stmt`. -/
theorem chunk44_cert : Chunk44Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
