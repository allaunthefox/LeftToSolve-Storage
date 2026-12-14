import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk02`

Process-isolated kernel certificate row `02` (`0` axioms):
Certified 10-term hyperbolic enclosure of `log 2 = 2 artanh(1/3)` inside `[6931471805 / 10^10, 6931471807 / 10^10]`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk02`. -/
abbrev Chunk02Stmt : Prop :=
  qpLeBool ⟨6931471805, 10000000000⟩ (artanhPartQ 10 ⟨1, 3⟩) = true ∧
  qpLeBool (artanhHiQ 10 ⟨1, 3⟩) ⟨6931471807, 10000000000⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk02Stmt`. -/
theorem chunk02_cert : Chunk02Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
