import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk31`

Process-isolated kernel certificate row `31` (`0` axioms):
Effective Baker four-logarithm separation Row 2 in `{log 2, log 3, log 5, log 7}`
(Septimal kleisma `4375 / 4374` comma: `5^4 · 7 = 4375` vs `2 · 3^7 = 4374`):
`4 log 5 + log 7 - log 2 - 7 log 3 ≥ 2285 / 10^7` at `(10, 8, 6, 6)`, paired with the negative-control
witness that coarse `N = 1` truncation straddles `0` (`baker4Log4375CoarseN1Lo < 0`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Lower enclosure for `4 log 5 + log 7 - log 2 - 7 log 3` at `(10, 8, 6, 6)`. -/
def baker4Log4375Lo : QPair :=
  let l2_lo := artanhPartQ 10 ⟨1, 3⟩
  let l2_hi := artanhHiQ 10 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 8 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 8 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 6 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 6 ⟨1, 13⟩)
  qpSub
    (qpSub (qpAdd (qpScaleInt 4 l5_lo) l7_lo) l2_hi)
    (qpScaleInt 7 l3_hi)

/-- Coarse `N = 1` lower enclosure for `4 log 5 + log 7 - log 2 - 7 log 3` (straddles `0`). -/
def baker4Log4375CoarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 1 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 1 ⟨1, 13⟩)
  qpSub
    (qpSub (qpAdd (qpScaleInt 4 l5_lo) l7_lo) l2_hi)
    (qpScaleInt 7 l3_hi)

/-- Proposition certified in isolated subprocess `Chunk31`. -/
abbrev Chunk31Stmt : Prop :=
  (5 : Nat) ^ 4 * 7 = 4375 ∧
  2 * ((3 : Nat) ^ 7) = 4374 ∧
  qpLeBool ⟨2285, 10000000⟩ baker4Log4375Lo = true ∧
  qpLtBool baker4Log4375CoarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk31Stmt`. -/
theorem chunk31_cert : Chunk31Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
