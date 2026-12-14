import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk60`

Process-isolated kernel certificate row `60` (`0` axioms):
Sprint 20 effective five-logarithm Baker separation in `{log 2, log 3, log 5, log 7, log 11}`
for the 11-limit Størmer superparticular comma `385 / 384` (`385` vs `384`):
certifies `Λ ≥ 26007 / 10^7 > 0` at truncation orders `(9, 7, 5, 5, 6)` via `log 11 = 2 log 3 + log(11/9)`,
paired with the negative-control witness that coarse `N = 1` truncation straddles `0` (`c60_coarseN1Lo < 0`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Lower `QPair` enclosure for `log(385 / 384)` in `{log 2, log 3, log 5, log 7, log 11}` at `(9, 7, 5, 5, 6)`. -/
def c60_fineLo : QPair :=
  let l2_lo := artanhPartQ 9 ⟨1, 3⟩
  let l2_hi := artanhHiQ 9 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 7 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 7 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 5 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 5 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 6 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-7) l2_hi) (qpScaleInt (-1) l3_hi)) (qpScaleInt 1 l5_lo)) (qpScaleInt 1 l7_lo)) (qpScaleInt 1 l11_lo))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c60_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 1 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 1 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 1 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-7) l2_hi) (qpScaleInt (-1) l3_hi)) (qpScaleInt 1 l5_lo)) (qpScaleInt 1 l7_lo)) (qpScaleInt 1 l11_lo))

/-- Proposition certified in isolated subprocess `Chunk60`. -/
abbrev Chunk60Stmt : Prop :=
  5 * 7 * 11 = 385 ∧
  (2 : Nat) ^ 7 * 3 = 384 ∧
  qpLeBool ⟨26007, 10000000⟩ c60_fineLo = true ∧
  qpLtBool c60_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk60Stmt`. -/
theorem chunk60_cert : Chunk60Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
