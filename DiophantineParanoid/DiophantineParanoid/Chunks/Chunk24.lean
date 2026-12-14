import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk24`

Process-isolated kernel certificate row `24` (`0` axioms):
Laurent Six-Exponentials `(d, ℓ) = (2, 3)` (`L = N^6, S = N^3, T = N^2`) exponent dominance
`C * N^11 < (N^6 * (N^6 - 1)) / 2` across `C = 1..6` at `N = 2 C + 2`, plus the sharp `C = 6, N = 13`
crossover (`10,752,962,364,222 < 11,649,040,147,836`).
-/

namespace DiophantineParanoid.Chunks

/-- Boolean check that `C * N^11 < (N^6 * (N^6 - 1)) / 2`. -/
def sixExpDominates (C N : Nat) : Bool :=
  decide (C * (N ^ 11) < (N ^ 6 * (N ^ 6 - 1)) / 2)

/-- Proposition certified in isolated subprocess `Chunk24`. -/
abbrev Chunk24Stmt : Prop :=
  sixExpDominates 1 4 = true ∧
  sixExpDominates 2 6 = true ∧
  sixExpDominates 3 8 = true ∧
  sixExpDominates 4 10 = true ∧
  sixExpDominates 5 12 = true ∧
  sixExpDominates 6 14 = true ∧
  sixExpDominates 6 13 = true ∧
  6 * (13 ^ 11) = 10752962364222 ∧
  (13 ^ 6 * (13 ^ 6 - 1)) / 2 = 11649040147836

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk24Stmt`. -/
theorem chunk24_cert : Chunk24Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
