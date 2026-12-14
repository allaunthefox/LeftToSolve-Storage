import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk45`

Process-isolated kernel certificate row `45` (`0` axioms):
Sprint 17 LeVeque `U_4` stage-`K = 3` (`liouvillePartQ 2 3 = 49 / 64`, next lacunary term `2^{-4!} = 1 / 16777216`)
degree-`4` integer polynomial `Q_{4, 3}(X) = (64 X - 49)^4 - 2 · 64^4`:
certifies root bracket `Q_{4, 3}(195483211 / 100000000) < 0 < Q_{4, 3}(12811188172257 / 6553600000000) ≤ 7292 / 1000`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Homogeneous numerator `q^4 · Q_{4, 3}(p / q)` for exact integer evaluation. -/
def c45_homogEval (p q : Int) : Int :=
  (-27789631 : Int) * (p ^ 0) * (q ^ 4) + (-30118144 : Int) * (p ^ 1) * (q ^ 3) + (59006976 : Int) * (p ^ 2) * (q ^ 2) + (-51380224 : Int) * (p ^ 3) * (q ^ 1) + (16777216 : Int) * (p ^ 4) * (q ^ 0)

/-- Proposition certified in isolated subprocess `Chunk45`. -/
abbrev Chunk45Stmt : Prop :=
  qpEqBool (liouvillePartQ 2 3) ⟨49, 64⟩ = true ∧
  decide (c45_homogEval 195483211 100000000 < 0) = true ∧
  decide (0 < c45_homogEval 12811188172257 6553600000000) = true ∧
  decide (1000 * c45_homogEval 12811188172257 6553600000000 ≤ 7292 * ((6553600000000 : Int) ^ 4)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk45Stmt`. -/
theorem chunk45_cert : Chunk45Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
