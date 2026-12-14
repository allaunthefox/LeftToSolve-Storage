import DiophantineParanoid.Transcendental.SiegelLemma

/-!
# Hot-Loaded Isolated Certificate Module `Chunk12`

Process-isolated kernel certificate row `12` (`0` axioms):
Thue–Siegel 2-node `{0, 1}` order-`3` degree-`6` auxiliary polynomial `X^3 (X - 1)^3` Hasse-jet certificate.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Transcendental

/-- Proposition certified in isolated subprocess `Chunk12`. -/
abbrev Chunk12Stmt : Prop :=
  let c : Nat → Int := fun j =>
    if j == 3 then -1 else if j == 4 then 3 else if j == 5 then -3 else if j == 6 then 1 else 0
  intFinSum 7 (fun j => hasseMonomialInt 0 j 0 * c j) = 0 ∧
  intFinSum 7 (fun j => hasseMonomialInt 0 j 1 * c j) = 0 ∧
  intFinSum 7 (fun j => hasseMonomialInt 0 j 2 * c j) = 0 ∧
  intFinSum 7 (fun j => hasseMonomialInt 1 j 0 * c j) = 0 ∧
  intFinSum 7 (fun j => hasseMonomialInt 1 j 1 * c j) = 0 ∧
  intFinSum 7 (fun j => hasseMonomialInt 1 j 2 * c j) = 0 ∧
  intFinSum 7 (fun j => hasseMonomialInt 0 j 3 * c j) = -1

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk12Stmt`. -/
theorem chunk12_cert : Chunk12Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
