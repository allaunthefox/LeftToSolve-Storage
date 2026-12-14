import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk28`

Process-isolated kernel certificate row `28` (`0` axioms):
Alladi–Robinson integer-cleared `n = 4, 5` Padé pair for `log(5/4)` (`(A_4, B_4) = (76050, 340812)`,
`(A_5, B_5) = (6140674, 27518940)`): non-zero determinant `A_4 B_5 - A_5 B_4 = -288` and rigorous
`N = 8` (`u = 1/9`) contraction `|B_4 log(5/4) - A_4| ≤ 11 / 10^6` and
`|B_5 log(5/4) - A_5| ≤ 3 / 10^6` (yielding uniform window `1 ≤ q ≤ 45454`, floor `1 / 55037880`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk28`. -/
abbrev Chunk28Stmt : Prop :=
  (76050 : Int) * 27518940 - 6140674 * 340812 = -288 ∧
  qpLeBool ⟨-11, 1000000⟩ (qpSub (qpScaleInt 340812 (artanhPartQ 8 ⟨1, 9⟩)) ⟨76050, 1⟩) = true ∧
  qpLeBool (qpSub (qpScaleInt 340812 (artanhHiQ 8 ⟨1, 9⟩)) ⟨76050, 1⟩) ⟨11, 1000000⟩ = true ∧
  qpLeBool ⟨-3, 1000000⟩ (qpSub (qpScaleInt 27518940 (artanhPartQ 8 ⟨1, 9⟩)) ⟨6140674, 1⟩) = true ∧
  qpLeBool (qpSub (qpScaleInt 27518940 (artanhHiQ 8 ⟨1, 9⟩)) ⟨6140674, 1⟩) ⟨3, 1000000⟩ = true ∧
  qpLeBool (qpScaleInt 45454 ⟨11, 1000000⟩) ⟨1, 2⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk28Stmt`. -/
theorem chunk28_cert : Chunk28Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
