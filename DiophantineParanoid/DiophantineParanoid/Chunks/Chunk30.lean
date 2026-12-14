import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk30`

Process-isolated kernel certificate row `30` (`0` axioms):
Effective Baker four-logarithm separation Row 1 in `{log 2, log 3, log 5, log 7}`
(Septimal `2401 / 2400` comma: `7^4 = 2401` vs `2^5 · 3 · 5^2 = 2400`):
`4 log 7 - 5 log 2 - log 3 - 2 log 5 ≥ 4165 / 10^7`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Lower enclosure for `4 log 7 - 5 log 2 - log 3 - 2 log 5` at `(N_2, N_{3/2}, N_{5/4}, N_{7/6}) = (10, 8, 6, 6)`. -/
def baker4Log2401Lo : QPair :=
  let l2_lo := artanhPartQ 10 ⟨1, 3⟩
  let l2_hi := artanhHiQ 10 ⟨1, 3⟩
  let l3_lo := qpAdd l2_lo (artanhPartQ 8 ⟨1, 5⟩)
  let l3_hi := qpAdd l2_hi (artanhHiQ 8 ⟨1, 5⟩)
  let l5_hi := qpAdd (qpScaleInt 2 l2_hi) (artanhHiQ 6 ⟨1, 9⟩)
  let l7_lo := qpAdd (qpAdd l2_lo l3_lo) (artanhPartQ 6 ⟨1, 13⟩)
  qpSub
    (qpSub
      (qpSub (qpScaleInt 4 l7_lo) (qpScaleInt 5 l2_hi))
      l3_hi)
    (qpScaleInt 2 l5_hi)

/-- Proposition certified in isolated subprocess `Chunk30`. -/
abbrev Chunk30Stmt : Prop :=
  (7 : Nat) ^ 4 = 2401 ∧
  (2 : Nat) ^ 5 * 3 * (5 ^ 2) = 2400 ∧
  qpLeBool ⟨4165, 10000000⟩ baker4Log2401Lo = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk30Stmt`. -/
theorem chunk30_cert : Chunk30Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
