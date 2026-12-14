import DiophantineParanoid.Transcendental.SiegelLemma

/-!
# Hot-Loaded Isolated Certificate Module `Chunk13`

Process-isolated kernel certificate row `13` (`0` axioms):
Thue–Siegel 3-node `{-1, 0, 1}` order-`3` degree-`9` auxiliary polynomial `X^3 (X^2 - 1)^3` Hasse-jet saturation certificate (`∑ T_i = 9 = deg P`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Transcendental

/-- Proposition certified in isolated subprocess `Chunk13`. -/
abbrev Chunk13Stmt : Prop :=
  let c : Nat → Int := fun j =>
    if j == 3 then -1 else if j == 5 then 3 else if j == 7 then -3 else if j == 9 then 1 else 0
  intFinSum 10 (fun j => hasseMonomialInt (-1) j 0 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt (-1) j 1 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt (-1) j 2 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 0 j 0 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 0 j 1 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 0 j 2 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 1 j 0 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 1 j 1 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 1 j 2 * c j) = 0 ∧
  intFinSum 10 (fun j => hasseMonomialInt 0 j 3 * c j) = -1

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk13Stmt`. -/
theorem chunk13_cert : Chunk13Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
