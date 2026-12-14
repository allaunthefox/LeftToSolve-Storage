import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk11`

Process-isolated kernel certificate row `11` (`0` axioms):
Alladi–Robinson `n = 4` Padé linear form contraction for `log(8/7)`: `|220641 * log(8/7) - 58925 / 2| ≤ 1 / 10^6`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk11`. -/
abbrev Chunk11Stmt : Prop :=
  qpLeBool ⟨-1, 1000000⟩ (qpSub (qpScaleInt 220641 (artanhPartQ 6 ⟨1, 15⟩)) ⟨58925, 2⟩) = true ∧
  qpLeBool (qpSub (qpScaleInt 220641 (artanhHiQ 6 ⟨1, 15⟩)) ⟨58925, 2⟩) ⟨1, 1000000⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk11Stmt`. -/
theorem chunk11_cert : Chunk11Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
