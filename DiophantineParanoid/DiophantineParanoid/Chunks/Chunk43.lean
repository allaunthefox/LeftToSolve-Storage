import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk43`

Process-isolated kernel certificate row `43` (`0` axioms):
Sprint 17 constructive `10^-6` rational enclosures for pure radical generators `2^0.16666666666666666` (`m = 3, 4, 5, 6`):
- `m = 3`: `1259921 / 10^6 < 2^0.3333333333333333 < 1259922 / 10^6`
- `m = 4`: `1189207 / 10^6 < 2^0.25 < 1189208 / 10^6`
- `m = 5`: `1148698 / 10^6 < 2^0.2 < 1148699 / 10^6`
- `m = 6`: `1122462 / 10^6 < 2^0.16666666666666666 < 1122463 / 10^6`
-/

namespace DiophantineParanoid.Chunks

/-- Proposition certified in isolated subprocess `Chunk43`. -/
abbrev Chunk43Stmt : Prop :=
  decide ((1259921 : Nat) ^ 3 < 2 * (1000000 ^ 3)) = true ∧
  decide (2 * (1000000 ^ 3) < (1259922 : Nat) ^ 3) = true ∧
  decide ((1189207 : Nat) ^ 4 < 2 * (1000000 ^ 4)) = true ∧
  decide (2 * (1000000 ^ 4) < (1189208 : Nat) ^ 4) = true ∧
  decide ((1148698 : Nat) ^ 5 < 2 * (1000000 ^ 5)) = true ∧
  decide (2 * (1000000 ^ 5) < (1148699 : Nat) ^ 5) = true ∧
  decide ((1122462 : Nat) ^ 6 < 2 * (1000000 ^ 6)) = true ∧
  decide (2 * (1000000 ^ 6) < (1122463 : Nat) ^ 6) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk43Stmt`. -/
theorem chunk43_cert : Chunk43Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
