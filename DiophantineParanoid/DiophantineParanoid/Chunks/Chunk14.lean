import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk14`

Process-isolated kernel certificate row `14` (`0` axioms):
Fourier–Hermite `e = exp(1)` convergent separation certificate across `[3/1, 8/3, 11/4, 19/7, 87/32, 106/39, 193/71]`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk14`. -/
abbrev Chunk14Stmt : Prop :=
  qpLtBool (expHiQ 11 ⟨1, 1⟩) ⟨3, 1⟩ = true ∧
  qpLtBool ⟨8, 3⟩ (expPartQ 11 ⟨1, 1⟩) = true ∧
  qpLtBool (expHiQ 11 ⟨1, 1⟩) ⟨11, 4⟩ = true ∧
  qpLtBool ⟨19, 7⟩ (expPartQ 11 ⟨1, 1⟩) = true ∧
  qpLtBool (expHiQ 11 ⟨1, 1⟩) ⟨87, 32⟩ = true ∧
  qpLtBool ⟨106, 39⟩ (expPartQ 11 ⟨1, 1⟩) = true ∧
  qpLtBool (expHiQ 11 ⟨1, 1⟩) ⟨193, 71⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk14Stmt`. -/
theorem chunk14_cert : Chunk14Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
