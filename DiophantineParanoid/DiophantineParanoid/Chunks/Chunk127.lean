import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk127`

Process-isolated kernel certificate row `127` (`0` axioms):
Sprint 26 7-logarithm `{log 2..log 17}` Størmer comma `12376 / 12375` (`2^3 · 7 · 13 · 17 = 12376` vs `3^2 · 5^3 · 11 = 12375`): `Λ ≥ 808 / 10^7 > 0`, paired with coarse `N = 1` straddle control `< 0`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

open DiophantineParanoid.Cert

/-- Fine `N = 8` lower `QPair` enclosure for `12376 / 12375`. -/
def c127_fineLo : QPair :=
  let l2_lo := artanhPartQ 9 ⟨1, 3⟩
  let l2_hi := artanhHiQ 9 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 9 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 9 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 9 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 9 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 9 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 9 ⟨1, 25⟩)
  let l17_lo := qpAdd (qpScaleInt 4 l2_lo) (artanhPartQ 9 ⟨1, 33⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 3 l2_lo) (qpScaleInt (-2) l3_hi)) (qpScaleInt (-3) l5_hi)) (qpScaleInt 1 l7_lo)) (qpScaleInt (-1) l11_hi)) (qpScaleInt 1 l13_lo)) (qpScaleInt 1 l17_lo))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c127_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 1 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 1 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 1 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 1 ⟨1, 25⟩)
  let l17_lo := qpAdd (qpScaleInt 4 l2_lo) (artanhPartQ 1 ⟨1, 33⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 3 l2_lo) (qpScaleInt (-2) l3_hi)) (qpScaleInt (-3) l5_hi)) (qpScaleInt 1 l7_lo)) (qpScaleInt (-1) l11_hi)) (qpScaleInt 1 l13_lo)) (qpScaleInt 1 l17_lo))

/-- Proposition certified in isolated subprocess `Chunk127`. -/
abbrev Chunk127Stmt : Prop :=
  (2 : Nat) ^ 3 * 7 * 13 * 17 = 12376 ∧
  (3 : Nat) ^ 2 * (5 ^ 3) * 11 = 12375 ∧
  qpLeBool ⟨808, 10000000⟩ c127_fineLo = true ∧
  qpLtBool c127_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk127Stmt`. -/
theorem chunk127_cert : Chunk127Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
