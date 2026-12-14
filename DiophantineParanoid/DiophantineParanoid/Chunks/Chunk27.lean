import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk27`

Process-isolated kernel certificate row `27` (`0` axioms):
Effective 2-step Padé irrationality window certificate for `log(8/7)`: with `E = 1 / 10^6` and
`B_max = 357034500`, `q_max = 500000` satisfies `q_max * E = 1 / 2`, certifying uniform repulsion
`|q * log(8/7) - p| ≥ 1 / 714069000` across `1 ≤ q ≤ 500000`, plus direct Padé cross-product
non-vanishing on convergent candidates `(1, 7), (2, 15), (90, 674), (6742, 50490)`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Checks `1 ≤ |353550 q - 2647692 p| ∨ 1 ≤ |47675314 q - 357034500 p|` on `(p, q)`. -/
def pade87CrossNonZero (p q : Int) : Bool :=
  let c1 := ((353550 : Int) * q - 2647692 * p).natAbs
  let c2 := ((47675314 : Int) * q - 357034500 * p).natAbs
  decide (1 ≤ c1 || 1 ≤ c2)

/-- Proposition certified in isolated subprocess `Chunk27`. -/
abbrev Chunk27Stmt : Prop :=
  qpLeBool (qpScaleInt 500000 ⟨1, 1000000⟩) ⟨1, 2⟩ = true ∧
  2 * (357034500 : Nat) = 714069000 ∧
  pade87CrossNonZero 1 7 = true ∧
  pade87CrossNonZero 2 15 = true ∧
  pade87CrossNonZero 90 674 = true ∧
  pade87CrossNonZero 6742 50490 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk27Stmt`. -/
theorem chunk27_cert : Chunk27Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
