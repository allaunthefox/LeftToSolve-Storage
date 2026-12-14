import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk61`

Process-isolated kernel certificate row `61` (`0` axioms):
Sprint 20 effective five-logarithm Baker separation in `{log 2, log 3, log 5, log 7, log 11}`
for the 11-limit Størmer superparticular comma `9801 / 9800` (`9801` vs `9800`):
certifies `Λ ≥ 1020 / 10^7 > 0` at truncation orders `(10, 8, 6, 5, 7)` via `log 11 = 2 log 3 + log(11/9)`,
paired with the negative-control witness that coarse `N = 1` truncation straddles `0` (`c61_coarseN1Lo < 0`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Lower `QPair` enclosure for `log(9801 / 9800)` in `{log 2, log 3, log 5, log 7, log 11}` at `(10, 8, 6, 5, 7)`. -/
def c61_fineLo : QPair :=
  let l2_lo := artanhPartQ 10 ⟨1, 3⟩
  let l2_hi := artanhHiQ 10 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 8 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 8 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 6 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 5 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 7 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-3) l2_hi) (qpScaleInt 4 l3_lo)) (qpScaleInt (-2) l5_hi)) (qpScaleInt (-2) l7_hi)) (qpScaleInt 2 l11_lo))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c61_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 1 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 1 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 1 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-3) l2_hi) (qpScaleInt 4 l3_lo)) (qpScaleInt (-2) l5_hi)) (qpScaleInt (-2) l7_hi)) (qpScaleInt 2 l11_lo))

/-- Proposition certified in isolated subprocess `Chunk61`. -/
abbrev Chunk61Stmt : Prop :=
  (3 : Nat) ^ 4 * (11 ^ 2) = 9801 ∧
  (2 : Nat) ^ 3 * (5 ^ 2) * (7 ^ 2) = 9800 ∧
  qpLeBool ⟨1020, 10000000⟩ c61_fineLo = true ∧
  qpLtBool c61_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk61Stmt`. -/
theorem chunk61_cert : Chunk61Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
