import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk42`

Process-isolated kernel certificate row `42` (`0` axioms):
Sprint 17 Eisenstein quintic field `ℚ[Y]/(Y^5 - 2)` `5 × 5` multiplication-matrix norm anisotropy
across all `31` non-zero binary vectors in `{0, 1}^5 \ {0}` plus alternating `1 - Y + Y^2 - Y^3 + Y^4`
(`det = 81`), vs reducible `Y^5 - 1` zero-divisor `det(M_{Y - 1}) = 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c42_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c42_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c42_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c42_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c42_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `5 × 5` multiplication matrix in `ℚ[Y]/(Y^5 - d)`. -/
def c42_multMat (d a0 a1 a2 a3 a4 : Int) (i j : Nat) : Int :=
  let coeff (k : Nat) : Int := match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
  c42_finSum 5 (fun k =>
    if j + k == i then coeff k
    else if j + k == i + 5 then d * coeff k
    else 0)

/-- Pointwise quintic norm anisotropy check at `(a_0, a_1, a_2, a_3, a_4)`. -/
def c42_pointOk (a0 a1 a2 a3 a4 : Int) : Bool :=
  let detM := c42_det 5 (c42_multMat 2 a0 a1 a2 a3 a4)
  if decide (a0 = 0) && decide (a1 = 0) && decide (a2 = 0) && decide (a3 = 0) && decide (a4 = 0) then decide (detM = 0) else !decide (detM = 0)

/-- Depth-2 loop over `a_0 ∈ {0, 1}`. -/
def c42_loop0 (a4 a3 a2 a1 : Int) : Nat → Bool
  | 0 => true
  | i0 + 1 => c42_pointOk (i0 : Int) a1 a2 a3 a4 && c42_loop0 a4 a3 a2 a1 i0

/-- Depth-2 loop over `a_1 ∈ {0, 1}`. -/
def c42_loop1 (a4 a3 a2 : Int) : Nat → Bool
  | 0 => true
  | i1 + 1 => c42_loop0 a4 a3 a2 (i1 : Int) 2 && c42_loop1 a4 a3 a2 i1

/-- Depth-2 loop over `a_2 ∈ {0, 1}`. -/
def c42_loop2 (a4 a3 : Int) : Nat → Bool
  | 0 => true
  | i2 + 1 => c42_loop1 a4 a3 (i2 : Int) 2 && c42_loop2 a4 a3 i2

/-- Depth-2 loop over `a_3 ∈ {0, 1}`. -/
def c42_loop3 (a4 : Int) : Nat → Bool
  | 0 => true
  | i3 + 1 => c42_loop2 a4 (i3 : Int) 2 && c42_loop3 a4 i3

/-- Depth-2 outer loop over `a_4 ∈ {0, 1}` (`2^5 = 32` binary vectors). -/
def c42_binAnisotropic : Nat → Bool
  | 0 => true
  | i4 + 1 => c42_loop3 (i4 : Int) 2 && c42_binAnisotropic i4

/-- Proposition certified in isolated subprocess `Chunk42`. -/
abbrev Chunk42Stmt : Prop :=
  c42_binAnisotropic 2 = true ∧
  c42_det 5 (c42_multMat 2 1 (-1) 1 (-1) 1) = 81 ∧
  c42_det 5 (c42_multMat 1 (-1) 1 0 0 0) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk42Stmt`. -/
theorem chunk42_cert : Chunk42Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
