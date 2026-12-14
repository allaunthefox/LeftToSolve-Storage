import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk20`

Process-isolated kernel certificate row `20` (`0` axioms):
LeVeque `U_2` Pell-Newton `√2` convergent tower (`577 / 408`, `665857 / 470832`) and stage `K = 3`
(`B_3 = 64, A_3 = 49`) quadratic polynomial `Q_3(X) = -5791 - 6272 X + 4096 X^2` evaluated at
`x_3 = 665857 / 470832 + 49 / 64 + 1 / 16777216`, certifying `0 < Q_3(x_3) ≤ 3 / 4096`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Stage `K = 3` rational sample `665857 / 470832 + 49 / 64 + 1 / 2^24`. -/
def levequeSampleK3 : QPair :=
  qpAdd (qpAdd ⟨665857, 470832⟩ ⟨49, 64⟩) ⟨1, 16777216⟩

/-- Evaluation of `Q_3(X) = -5791 - 6272 X + 4096 X^2` on `QPair`. -/
def evalLevequeQ3 (x : QPair) : QPair :=
  qpAdd (qpAdd ⟨-5791, 1⟩ (qpScaleInt (-6272) x)) (qpScaleInt 4096 (qpMul x x))

/-- Proposition certified in isolated subprocess `Chunk20`. -/
abbrev Chunk20Stmt : Prop :=
  (577 : Int) * 577 - 2 * 408 * 408 = 1 ∧
  (665857 : Int) * 665857 - 2 * 470832 * 470832 = 1 ∧
  qpEqBool (liouvillePartQ 2 3) ⟨49, 64⟩ = true ∧
  qpLtBool ⟨0, 1⟩ (evalLevequeQ3 levequeSampleK3) = true ∧
  qpLeBool (evalLevequeQ3 levequeSampleK3) ⟨3, 4096⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk20Stmt`. -/
theorem chunk20_cert : Chunk20Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
