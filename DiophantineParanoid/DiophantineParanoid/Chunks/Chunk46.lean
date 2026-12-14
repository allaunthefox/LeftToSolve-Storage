import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk46`

Process-isolated kernel certificate row `46` (`0` axioms):
Sprint 17 LeVeque `U_5` stage-`K = 3` (`liouvillePartQ 2 3 = 49 / 64`, next lacunary term `2^{-4!} = 1 / 16777216`)
degree-`5` integer polynomial `Q_{5, 3}(X) = (64 X - 49)^5 - 2 · 64^5`:
certifies root bracket `Q_{5, 3}(38286467 / 20000000) < 0 < Q_{5, 3}(12545709962721 / 6553600000000) ≤ 603918 / 1000`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Homogeneous numerator `q^5 · Q_{5, 3}(p / q)` for exact integer evaluation. -/
def c46_homogEval (p q : Int) : Int :=
  (-2429958897 : Int) * (p ^ 0) * (q ^ 5) + (1844736320 : Int) * (p ^ 1) * (q ^ 4) + (-4818903040 : Int) * (p ^ 2) * (q ^ 3) + (6294077440 : Int) * (p ^ 3) * (q ^ 2) + (-4110417920 : Int) * (p ^ 4) * (q ^ 1) + (1073741824 : Int) * (p ^ 5) * (q ^ 0)

/-- Proposition certified in isolated subprocess `Chunk46`. -/
abbrev Chunk46Stmt : Prop :=
  qpEqBool (liouvillePartQ 2 3) ⟨49, 64⟩ = true ∧
  decide (c46_homogEval 38286467 20000000 < 0) = true ∧
  decide (0 < c46_homogEval 12545709962721 6553600000000) = true ∧
  decide (1000 * c46_homogEval 12545709962721 6553600000000 ≤ 603918 * ((6553600000000 : Int) ^ 5)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk46Stmt`. -/
theorem chunk46_cert : Chunk46Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
