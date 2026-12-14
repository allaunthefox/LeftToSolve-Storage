import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk18`

Process-isolated kernel certificate row `18` (`0` axioms):
Bombieri–Vaaler `3 × 4` GCD reduction (`D = gcd(8, 8, 8, 24) = 8`): primitive kernel solution
`x = (1, 1, 1, -3)` achieves height `3 ≤ ⌊√(768 / 8^2)⌋ = ⌊√12⌋ = 3`, strictly beating classic
`L^1` Siegel box `(4 * 2)^3 - 1 = 511`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Proposition certified in isolated subprocess `Chunk18`. -/
abbrev Chunk18Stmt : Prop :=
  Nat.gcd (Nat.gcd 8 8) (Nat.gcd 8 24) = 8 ∧
  (2 : Int) * 1 + 2 * 1 + 2 * 1 + 2 * (-3) = 0 ∧
  (2 : Int) * 1 + (-2) * 1 + 0 * 1 + 0 * (-3) = 0 ∧
  (0 : Int) * 1 + 2 * 1 + (-2) * 1 + 0 * (-3) = 0 ∧
  qpLeBool ⟨3 * 3, 1⟩ ⟨768, 64⟩ = true ∧
  qpLtBool ⟨3, 1⟩ ⟨511, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk18Stmt`. -/
theorem chunk18_cert : Chunk18Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
