import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk21`

Process-isolated kernel certificate row `21` (`0` axioms):
LeVeque `U_2` degree-1 linear repulsion grid: for `s_2 = 577 / 408 + 3 / 4 = 883 / 408` (`K = 2, B_2 = 4`),
every linear form `|q * s_2 - p|` across `1 ≤ q ≤ 12` and `0 ≤ p ≤ 28` (`348` forms) satisfies
`|q * s_2 - p| ≥ 1 / (10 * q * 4^2) = 1 / (160 * q)`, separating `ξ₂ ∈ U_2` from `U_1`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Checks `|q * (883 / 408) - p| ≥ 1 / (160 * q)` via cross-multiplied integer arithmetic
`160 * q * |883 * q - 408 * p| ≥ 408` across `1 ≤ q ≤ Q, 0 ≤ p ≤ P`. -/
def levequeLinearRepulsionOk (Q P : Nat) : Bool :=
  let rec loopQ : Nat → Bool
    | 0 => true
    | q + 1 =>
      let qv : Int := ((q + 1 : Nat) : Int)
      let rec loopP : Nat → Bool
        | 0 =>
          let diff0 := (883 * qv).natAbs
          decide (408 ≤ 160 * (q + 1) * diff0)
        | p + 1 =>
          let pv : Int := ((p + 1 : Nat) : Int)
          let diff := (883 * qv - 408 * pv).natAbs
          decide (408 ≤ 160 * (q + 1) * diff) && loopP p
      loopP P && loopQ q
  loopQ Q

/-- Proposition certified in isolated subprocess `Chunk21`. -/
abbrev Chunk21Stmt : Prop :=
  qpEqBool (qpAdd ⟨577, 408⟩ ⟨3, 4⟩) ⟨883, 408⟩ = true ∧
  levequeLinearRepulsionOk 12 28 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk21Stmt`. -/
theorem chunk21_cert : Chunk21Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
