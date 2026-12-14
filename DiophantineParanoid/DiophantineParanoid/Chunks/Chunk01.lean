import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk01`

Process-isolated kernel certificate row `01` (`0` axioms):
Certified 8-term Taylor enclosure of `√e = exp(1/2)` inside `[16487212 / 10^7, 16487213 / 10^7]`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk01`. -/
abbrev Chunk01Stmt : Prop :=
  qpLeBool ⟨16487212, 10000000⟩ (expPartQ 8 ⟨1, 2⟩) = true ∧
  qpLeBool (expHiQ 8 ⟨1, 2⟩) ⟨16487213, 10000000⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk01Stmt`. -/
theorem chunk01_cert : Chunk01Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
