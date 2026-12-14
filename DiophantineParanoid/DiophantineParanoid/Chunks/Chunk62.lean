import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk62`

Process-isolated kernel certificate row `62` (`0` axioms):
Sprint 20 effective five-logarithm Baker separation in `{log 2, log 3, log 5, log 7, log 11}`
for the 11-limit Størmer superparticular comma `441 / 440` (`441` vs `440`):
certifies `Λ ≥ 22701 / 10^7 > 0` at truncation orders `(9, 7, 5, 5, 6)` via `log 11 = 2 log 3 + log(11/9)`,
paired with the negative-control witness that coarse `N = 1` truncation straddles `0` (`c62_coarseN1Lo < 0`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Lower `QPair` enclosure for `log(441 / 440)` in `{log 2, log 3, log 5, log 7, log 11}` at `(9, 7, 5, 5, 6)`. -/
def c62_fineLo : QPair :=
  let l2_lo := artanhPartQ 9 ⟨1, 3⟩
  let l2_hi := artanhHiQ 9 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 7 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 7 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 5 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 5 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 6 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-3) l2_hi) (qpScaleInt 2 l3_lo)) (qpScaleInt (-1) l5_hi)) (qpScaleInt 2 l7_lo)) (qpScaleInt (-1) l11_hi))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c62_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 1 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 1 ⟨1, 13⟩)
  let l11_hi := qpAdd (qpScaleInt 2 l3_hi) (artanhHiQ 1 ⟨1, 10⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-3) l2_hi) (qpScaleInt 2 l3_lo)) (qpScaleInt (-1) l5_hi)) (qpScaleInt 2 l7_lo)) (qpScaleInt (-1) l11_hi))

/-- Proposition certified in isolated subprocess `Chunk62`. -/
abbrev Chunk62Stmt : Prop :=
  (3 : Nat) ^ 2 * (7 ^ 2) = 441 ∧
  (2 : Nat) ^ 3 * 5 * 11 = 440 ∧
  qpLeBool ⟨22701, 10000000⟩ c62_fineLo = true ∧
  qpLtBool c62_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk62Stmt`. -/
theorem chunk62_cert : Chunk62Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
