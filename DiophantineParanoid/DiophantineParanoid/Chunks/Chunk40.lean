import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk40`

Process-isolated kernel certificate row `40` (`0` axioms):
Sprint 17 Eisenstein cubic field `ℚ[Y]/(Y^3 - 2)` multiplication-matrix norm anisotropy
(`det(M_A) = a_0^3 + 2 a_1^3 + 4 a_2^3 - 6 a_0 a_1 a_2 ≠ 0` across all `124` non-zero vectors
`(a_0, a_1, a_2) ∈ [-2, 2]^3 \ {0}`) vs reducible `ℚ[Y]/(Y^3 - 1)` zero-divisor collapse
(`det(M_{Y - 1}) = 0`).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c40_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c40_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c40_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c40_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c40_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `3 × 3` multiplication matrix of `a_0 + a_1 Y + a_2 Y^2` in `ℚ[Y]/(Y^3 - d)`. -/
def c40_multMat (d a0 a1 a2 : Int) (i j : Nat) : Int :=
  let coeff (k : Nat) : Int := match k with | 0 => a0 | 1 => a1 | _ => a2
  c40_finSum 3 (fun k =>
    if j + k == i then coeff k
    else if j + k == i + 3 then d * coeff k
    else 0)

/-- Pointwise cubic norm anisotropy & closed-form test at `(a_0, a_1, a_2)`. -/
def c40_pointOk (a0 a1 a2 : Int) : Bool :=
  let detM := c40_det 3 (c40_multMat 2 a0 a1 a2)
  let closed := a0 * a0 * a0 + 2 * a1 * a1 * a1 + 4 * a2 * a2 * a2 - 6 * a0 * a1 * a2
  decide (detM = closed) && (if decide (a0 = 0) && decide (a1 = 0) && decide (a2 = 0) then decide (detM = 0) else !decide (detM = 0))

/-- Depth-5 inner loop over `a_0 ∈ [-2, 2]`. -/
def c40_loop0 (a2 a1 : Int) : Nat → Bool
  | 0 => true
  | i0 + 1 => c40_pointOk ((i0 : Int) - 2) a1 a2 && c40_loop0 a2 a1 i0

/-- Depth-5 middle loop over `a_1 ∈ [-2, 2]`. -/
def c40_loop1 (a2 : Int) : Nat → Bool
  | 0 => true
  | i1 + 1 => c40_loop0 a2 ((i1 : Int) - 2) 5 && c40_loop1 a2 i1

/-- Depth-5 outer loop over `a_2 ∈ [-2, 2]` (`5^3 = 125` lattice vectors). -/
def c40_gridAnisotropic : Nat → Bool
  | 0 => true
  | i2 + 1 => c40_loop1 ((i2 : Int) - 2) 5 && c40_gridAnisotropic i2

/-- Proposition certified in isolated subprocess `Chunk40`. -/
abbrev Chunk40Stmt : Prop :=
  c40_gridAnisotropic 5 = true ∧
  c40_det 3 (c40_multMat 1 (-1) 1 0) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk40Stmt`. -/
theorem chunk40_cert : Chunk40Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
