import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk29`

Process-isolated kernel certificate row `29` (`0` axioms):
Degree-`7` shifted Legendre–Padé polynomial `P_7(t) = ∑_{k=0}^7 (-1)^k C(7, k) C(7+k, k) t^k`:
exact moment vanishing `∫_0^1 t^j P_7(t) dt = 0` for `j = 0..6` and exact top moment
`∫_0^1 t^7 P_7(t) dt = -1 / 51480` (`-(7!)^2 / 15!`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk29`. -/
abbrev Chunk29Stmt : Prop :=
  qpEqBool (legendreMomentQ 7 0) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 1) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 2) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 3) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 4) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 5) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 6) ⟨0, 1⟩ = true ∧
  qpEqBool (legendreMomentQ 7 7) ⟨-1, 51480⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk29Stmt`. -/
theorem chunk29_cert : Chunk29Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
