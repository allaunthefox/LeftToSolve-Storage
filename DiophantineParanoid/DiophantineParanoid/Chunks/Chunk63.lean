import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk63`

Process-isolated kernel certificate row `63` (`0` axioms):
Sprint 20 effective five-logarithm Baker separation in `{log 2, log 3, log 5, log 7, log 11}`
for the 11-limit Størmer superparticular comma `540 / 539` (`540` vs `539`):
certifies `Λ ≥ 18535 / 10^7 > 0` at truncation orders `(9, 7, 5, 5, 6)` via `log 11 = 2 log 3 + log(11/9)`,
paired with the negative-control witness that coarse `N = 1` truncation straddles `0` (`c63_coarseN1Lo < 0`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Lower `QPair` enclosure for `log(540 / 539)` in `{log 2, log 3, log 5, log 7, log 11}` at `(9, 7, 5, 5, 6)`. -/
def c63_fineLo : QPair :=
  let l2_lo := artanhPartQ 9 ⟨1, 3⟩
  let l2_hi := artanhHiQ 9 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 7 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 7 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 5 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 5 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 6 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 2 l2_lo) (qpScaleInt 3 l3_lo)) (qpScaleInt 1 l5_lo)) (qpScaleInt (-2) l7_hi)) (qpScaleInt (-1) l11_hi))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c63_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 1 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 1 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 1 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt 2 l2_lo) (qpScaleInt 3 l3_lo)) (qpScaleInt 1 l5_lo)) (qpScaleInt (-2) l7_hi)) (qpScaleInt (-1) l11_hi))

/-- Proposition certified in isolated subprocess `Chunk63`. -/
abbrev Chunk63Stmt : Prop :=
  (2 : Nat) ^ 2 * (3 ^ 3) * 5 = 540 ∧
  (7 : Nat) ^ 2 * 11 = 539 ∧
  qpLeBool ⟨18535, 10000000⟩ c63_fineLo = true ∧
  qpLtBool c63_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk63Stmt`. -/
theorem chunk63_cert : Chunk63Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
