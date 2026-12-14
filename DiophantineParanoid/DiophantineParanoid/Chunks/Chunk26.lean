import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk26`

Process-isolated kernel certificate row `26` (`0` axioms):
Alladi–Robinson integer-cleared `n = 4, 5` Padé pair for `log(8/7)` (`(A_4, B_4) = (353550, 2647692)`,
`(A_5, B_5) = (47675314, 357034500)`): non-zero determinant `A_4 B_5 - A_5 B_4 = -288` and rigorous
`N = 7` hyperbolic enclosure `|B_4 log(8/7) - A_4| ≤ 1 / 10^6` and `|B_5 log(8/7) - A_5| ≤ 1 / (5 * 10^6)`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk26`. -/
abbrev Chunk26Stmt : Prop :=
  (353550 : Int) * 357034500 - 47675314 * 2647692 = -288 ∧
  qpLeBool ⟨-1, 1000000⟩ (qpSub (qpScaleInt 2647692 (artanhPartQ 7 ⟨1, 15⟩)) ⟨353550, 1⟩) = true ∧
  qpLeBool (qpSub (qpScaleInt 2647692 (artanhHiQ 7 ⟨1, 15⟩)) ⟨353550, 1⟩) ⟨1, 1000000⟩ = true ∧
  qpLeBool ⟨-1, 5000000⟩ (qpSub (qpScaleInt 357034500 (artanhPartQ 7 ⟨1, 15⟩)) ⟨47675314, 1⟩) = true ∧
  qpLeBool (qpSub (qpScaleInt 357034500 (artanhHiQ 7 ⟨1, 15⟩)) ⟨47675314, 1⟩) ⟨1, 5000000⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk26Stmt`. -/
theorem chunk26_cert : Chunk26Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
