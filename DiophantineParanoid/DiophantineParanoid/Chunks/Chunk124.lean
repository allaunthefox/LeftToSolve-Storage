import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk124`

Process-isolated kernel certificate row `124` (`0` axioms):
Sprint 26 6-logarithm `{log 2..log 13}` Størmer comma `1716 / 1715` (`2^2 · 3 · 11 · 13 = 1716` vs `5 · 7^3 = 1715`): `Λ ≥ 5829 / 10^7 > 0`, paired with coarse `N = 1` straddle control `< 0`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

open DiophantineParanoid.Cert

/-- Fine `N = 8` lower `QPair` enclosure for `1716 / 1715`. -/
def c124_fineLo : QPair :=
  let l2_lo := artanhPartQ 8 ⟨1, 3⟩
  let l2_hi := artanhHiQ 8 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 8 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 8 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 8 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 8 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 8 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 8 ⟨1, 25⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 2 l2_lo) (qpScaleInt 1 l3_lo)) (qpScaleInt (-1) l5_hi)) (qpScaleInt (-3) l7_hi)) (qpScaleInt 1 l11_lo)) (qpScaleInt 1 l13_lo))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c124_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 1 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 1 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 1 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 1 ⟨1, 25⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 2 l2_lo) (qpScaleInt 1 l3_lo)) (qpScaleInt (-1) l5_hi)) (qpScaleInt (-3) l7_hi)) (qpScaleInt 1 l11_lo)) (qpScaleInt 1 l13_lo))

/-- Proposition certified in isolated subprocess `Chunk124`. -/
abbrev Chunk124Stmt : Prop :=
  (2 : Nat) ^ 2 * 3 * 11 * 13 = 1716 ∧
  (5 : Nat) * (7 ^ 3) = 1715 ∧
  qpLeBool ⟨5829, 10000000⟩ c124_fineLo = true ∧
  qpLtBool c124_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk124Stmt`. -/
theorem chunk124_cert : Chunk124Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
