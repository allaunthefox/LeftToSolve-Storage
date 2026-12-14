import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk56`

Process-isolated kernel certificate row `56` (`0` axioms):
Sprint 19 4 × 4 Confluent Vandermonde on `[(-1)^{(2)}, 2^{(2)}]` (`det = 3^4 = 81`) + colliding-node control `[2^{(2)}, 2^{(2)}]` (`det = 0`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c56_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c56_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c56_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c56_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c56_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- Structural integer power `x ^ k`. -/
def c56_pow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * c56_pow x k

/-- Node coordinate `β_k` for jet index `k ∈ [0..3]`. -/
def c56_node (k : Nat) : Int :=
  match k with
  | 0 => (-1)
  | 1 => (-1)
  | 2 => 2
  | _ => 2

/-- Local jet derivative order `r_k` for jet index `k ∈ [0..3]`. -/
def c56_ord (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 1

/-- Confluent Hasse–Vandermonde entry `C(j, r_i) · β_i^(j - r_i)`. -/
def c56_vdm (i j : Nat) : Int :=
  let r := c56_ord i
  if j < r then 0
  else ((certBinom j r : Nat) : Int) * c56_pow (c56_node i) (j - r)

/-- Unnormalized exponential-polynomial Wronskian entry `r_c! · C(j, r_c) · β_c^(j - r_c)` at `X = 0`. -/
def c56_wron (j c : Nat) : Int :=
  let r := c56_ord c
  if j < r then 0
  else ((factNat r * certBinom j r : Nat) : Int) * c56_pow (c56_node c) (j - r)

/-- Proposition certified in isolated subprocess `Chunk56`. -/
abbrev Chunk56Stmt : Prop :=
  c56_det 4 c56_vdm = 81 ∧
  c56_det 4 c56_wron = 81 ∧
  c56_det 4 (fun i j => if j < (i % 2) then 0 else ((certBinom j (i % 2) : Nat) : Int) * c56_pow 2 (j - (i % 2))) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk56Stmt`. -/
theorem chunk56_cert : Chunk56Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
