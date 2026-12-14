import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk10`

Process-isolated kernel certificate row `10` (`0` axioms):
Shifted Legendre–Padé `P_6(t)` orthogonality moments `∫_0^1 t^j P_6(t) dt = 0` (`0 ≤ j < 6`) and diagonal moment `1 / 12012`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk10`. -/
abbrev Chunk10Stmt : Prop :=
  qpEqBool (legendreMomentQ 6 0) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 6 1) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 6 2) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 6 3) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 6 4) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 6 5) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 6 6) ⟨1, 12012⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk10Stmt`. -/
theorem chunk10_cert : Chunk10Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
