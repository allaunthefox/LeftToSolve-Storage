import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk00`

Process-isolated kernel certificate row `00` (`0` axioms):
Certified 11-term Taylor enclosure of `e = exp(1)` inside `[27182818 / 10^7, 27182819 / 10^7]`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk00`. -/
abbrev Chunk00Stmt : Prop :=
  qpLeBool ⟨27182818, 10000000⟩ (expPartQ 11 ⟨1, 1⟩) = true ∧
  qpLeBool (expHiQ 11 ⟨1, 1⟩) ⟨27182819, 10000000⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk00Stmt`. -/
theorem chunk00_cert : Chunk00Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
