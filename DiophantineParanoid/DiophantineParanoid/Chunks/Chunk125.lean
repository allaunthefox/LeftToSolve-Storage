import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk125`

Process-isolated kernel certificate row `125` (`0` axioms):
Sprint 26 6-logarithm `{log 2..log 13}` Størmer comma `2080 / 2079` (`2^5 · 5 · 13 = 2080` vs `3^3 · 7 · 11 = 2079`): `Λ ≥ 4808 / 10^7 > 0`, paired with coarse `N = 1` straddle control `< 0`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

open DiophantineParanoid.Cert

/-- Fine `N = 8` lower `QPair` enclosure for `2080 / 2079`. -/
def c125_fineLo : QPair :=
  let l2_lo := artanhPartQ 8 ⟨1, 3⟩
  let l2_hi := artanhHiQ 8 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 8 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 8 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 8 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 8 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 8 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 8 ⟨1, 25⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 5 l2_lo) (qpScaleInt (-3) l3_hi)) (qpScaleInt 1 l5_lo)) (qpScaleInt (-1) l7_hi)) (qpScaleInt (-1) l11_hi)) (qpScaleInt 1 l13_lo))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c125_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 1 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 1 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 1 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 1 ⟨1, 25⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 5 l2_lo) (qpScaleInt (-3) l3_hi)) (qpScaleInt 1 l5_lo)) (qpScaleInt (-1) l7_hi)) (qpScaleInt (-1) l11_hi)) (qpScaleInt 1 l13_lo))

/-- Proposition certified in isolated subprocess `Chunk125`. -/
abbrev Chunk125Stmt : Prop :=
  (2 : Nat) ^ 5 * 5 * 13 = 2080 ∧
  (3 : Nat) ^ 3 * 7 * 11 = 2079 ∧
  qpLeBool ⟨4808, 10000000⟩ c125_fineLo = true ∧
  qpLtBool c125_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk125Stmt`. -/
theorem chunk125_cert : Chunk125Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
