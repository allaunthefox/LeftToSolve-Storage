import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk19`

Process-isolated kernel certificate row `19` (`0` axioms):
Exhaustive `360`-point quadratic norm non-vanishing grid `|p^2 - 2 q^2| ≥ 1` across all
`1 ≤ q ≤ 15` and `1 ≤ p ≤ 24`, certifying rational repulsion around `√2`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure boolean checker that `(p + 1)^2 != 2 * (q + 1)^2` for `0 ≤ p < P, 0 ≤ q < Q`. -/
def normSqrt2GridOk (P Q : Nat) : Bool :=
  let rec loopQ : Nat → Bool
    | 0 => true
    | q + 1 =>
      let rec loopP : Nat → Bool
        | 0 => true
        | p + 1 =>
          let pv := p + 1
          let qv := q + 1
          (!(pv * pv == 2 * qv * qv)) && loopP p
      loopP P && loopQ q
  loopQ Q

/-- Proposition certified in isolated subprocess `Chunk19`. -/
abbrev Chunk19Stmt : Prop :=
  normSqrt2GridOk 24 15 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk19Stmt`. -/
theorem chunk19_cert : Chunk19Stmt :=
  rfl

end DiophantineParanoid.Chunks
