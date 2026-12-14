import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk57`

Process-isolated kernel certificate row `57` (`0` axioms):
Sprint 19 5 × 5 Confluent Vandermonde & Exponential-Polynomial Wronskian on `[(-1)^{(2)}, 1^{(2)}, 3^{(1)}]` (`det = 1024`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c57_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c57_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c57_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c57_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c57_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- Structural integer power `x ^ k`. -/
def c57_pow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * c57_pow x k

/-- Node coordinate `β_k` for jet index `k ∈ [0..4]`. -/
def c57_node (k : Nat) : Int :=
  match k with
  | 0 => (-1)
  | 1 => (-1)
  | 2 => 1
  | 3 => 1
  | _ => 3

/-- Local jet derivative order `r_k` for jet index `k ∈ [0..4]`. -/
def c57_ord (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 0

/-- Confluent Hasse–Vandermonde entry `C(j, r_i) · β_i^(j - r_i)`. -/
def c57_vdm (i j : Nat) : Int :=
  let r := c57_ord i
  if j < r then 0
  else ((certBinom j r : Nat) : Int) * c57_pow (c57_node i) (j - r)

/-- Unnormalized exponential-polynomial Wronskian entry `r_c! · C(j, r_c) · β_c^(j - r_c)` at `X = 0`. -/
def c57_wron (j c : Nat) : Int :=
  let r := c57_ord c
  if j < r then 0
  else ((factNat r * certBinom j r : Nat) : Int) * c57_pow (c57_node c) (j - r)

/-- Proposition certified in isolated subprocess `Chunk57`. -/
abbrev Chunk57Stmt : Prop :=
  c57_det 5 c57_vdm = 1024 ∧
  c57_det 5 c57_wron = 1024

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk57Stmt`. -/
theorem chunk57_cert : Chunk57Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
