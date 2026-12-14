import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk126`

Process-isolated kernel certificate row `126` (`0` axioms):
Sprint 26 7-logarithm `{log 2..log 17}` Størmer comma `715 / 714` (`5 · 11 · 13 = 715` vs `2 · 3 · 7 · 17 = 714`): `Λ ≥ 13995 / 10^7 > 0`, paired with coarse `N = 1` straddle control `< 0`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

open DiophantineParanoid.Cert

/-- Fine `N = 8` lower `QPair` enclosure for `715 / 714`. -/
def c126_fineLo : QPair :=
  let l2_lo := artanhPartQ 8 ⟨1, 3⟩
  let l2_hi := artanhHiQ 8 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 8 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 8 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 8 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 8 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 8 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 8 ⟨1, 25⟩)
  let l17_hi := qpAdd (qpScaleInt 4 l2_hi) (artanhHiQ 8 ⟨1, 33⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-1) l2_hi) (qpScaleInt (-1) l3_hi)) (qpScaleInt 1 l5_lo)) (qpScaleInt (-1) l7_hi)) (qpScaleInt 1 l11_lo)) (qpScaleInt 1 l13_lo)) (qpScaleInt (-1) l17_hi))

/-- Coarse `N = 1` lower `QPair` enclosure (straddles `0`). -/
def c126_coarseN1Lo : QPair :=
  let l2_lo := artanhPartQ 1 ⟨1, 3⟩
  let l2_hi := artanhHiQ 1 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 1 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 1 ⟨1, 5⟩)
  let l5_lo := qpAdd (qpScaleInt 2 l2_lo) (artanhPartQ 1 ⟨1, 9⟩)
  let l7_hi := qpAdd (qpAdd l2_hi l3_hi) (artanhHiQ 1 ⟨1, 13⟩)
  let l11_lo := qpAdd (qpScaleInt 2 l3_lo) (artanhPartQ 1 ⟨1, 10⟩)
  let l13_lo := qpAdd (qpAdd (qpScaleInt 2 l2_lo) l3_lo) (artanhPartQ 1 ⟨1, 25⟩)
  let l17_hi := qpAdd (qpScaleInt 4 l2_hi) (artanhHiQ 1 ⟨1, 33⟩)
  (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpAdd (qpScaleInt (-1) l2_hi) (qpScaleInt (-1) l3_hi)) (qpScaleInt 1 l5_lo)) (qpScaleInt (-1) l7_hi)) (qpScaleInt 1 l11_lo)) (qpScaleInt 1 l13_lo)) (qpScaleInt (-1) l17_hi))

/-- Proposition certified in isolated subprocess `Chunk126`. -/
abbrev Chunk126Stmt : Prop :=
  (5 : Nat) * 11 * 13 = 715 ∧
  (2 : Nat) * 3 * 7 * 17 = 714 ∧
  qpLeBool ⟨13995, 10000000⟩ c126_fineLo = true ∧
  qpLtBool c126_coarseN1Lo ⟨0, 1⟩ = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk126Stmt`. -/
theorem chunk126_cert : Chunk126Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
