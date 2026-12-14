import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk41`

Process-isolated kernel certificate row `41` (`0` axioms):
Sprint 17 Eisenstein quartic field `ℚ[Y]/(Y^4 - 2)` multiplication-matrix norm anisotropy across all
`80` non-zero vectors in `[-1, 1]^4 \ {0}`, contrasted with non-Eisenstein `Y^4 - 4 = (Y^2 - 2)(Y^2 + 2)`
where `Y^2 - 2` has `det(M_{Y^2 - 2}) = 0` (`p^2 = 4 ∣ 4` violates Eisenstein!).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c41_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c41_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c41_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c41_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c41_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `4 × 4` multiplication matrix of `a_0 + a_1 Y + a_2 Y^2 + a_3 Y^3` in `ℚ[Y]/(Y^4 - d)`. -/
def c41_multMat (d a0 a1 a2 a3 : Int) (i j : Nat) : Int :=
  let coeff (k : Nat) : Int := match k with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  c41_finSum 4 (fun k =>
    if j + k == i then coeff k
    else if j + k == i + 4 then d * coeff k
    else 0)

/-- Pointwise quartic norm anisotropy check at `(a_0, a_1, a_2, a_3)`. -/
def c41_pointOk (a0 a1 a2 a3 : Int) : Bool :=
  let detM := c41_det 4 (c41_multMat 2 a0 a1 a2 a3)
  if decide (a0 = 0) && decide (a1 = 0) && decide (a2 = 0) && decide (a3 = 0) then decide (detM = 0) else !decide (detM = 0)

/-- Depth-3 loop over `a_0 ∈ [-1, 1]`. -/
def c41_loop0 (a3 a2 a1 : Int) : Nat → Bool
  | 0 => true
  | i0 + 1 => c41_pointOk ((i0 : Int) - 1) a1 a2 a3 && c41_loop0 a3 a2 a1 i0

/-- Depth-3 loop over `a_1 ∈ [-1, 1]`. -/
def c41_loop1 (a3 a2 : Int) : Nat → Bool
  | 0 => true
  | i1 + 1 => c41_loop0 a3 a2 ((i1 : Int) - 1) 3 && c41_loop1 a3 a2 i1

/-- Depth-3 loop over `a_2 ∈ [-1, 1]`. -/
def c41_loop2 (a3 : Int) : Nat → Bool
  | 0 => true
  | i2 + 1 => c41_loop1 a3 ((i2 : Int) - 1) 3 && c41_loop2 a3 i2

/-- Depth-3 outer loop over `a_3 ∈ [-1, 1]` (`3^4 = 81` lattice vectors). -/
def c41_gridAnisotropic : Nat → Bool
  | 0 => true
  | i3 + 1 => c41_loop2 ((i3 : Int) - 1) 3 && c41_gridAnisotropic i3

/-- Proposition certified in isolated subprocess `Chunk41`. -/
abbrev Chunk41Stmt : Prop :=
  c41_gridAnisotropic 3 = true ∧
  c41_det 4 (c41_multMat 4 (-2) 0 1 0) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk41Stmt`. -/
theorem chunk41_cert : Chunk41Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
