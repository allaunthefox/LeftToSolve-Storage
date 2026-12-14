import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk58`

Process-isolated kernel certificate row `58` (`0` axioms):
Sprint 19 5 × 5 Higher-Jet Exponential-Polynomial Wronskian on `[(-1)^{(3)}, 2^{(2)}]` (`det V = 729`, `det W = 2! · 729 = 1458`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c58_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c58_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c58_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c58_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c58_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- Structural integer power `x ^ k`. -/
def c58_pow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * c58_pow x k

/-- Node coordinate `β_k` for jet index `k ∈ [0..4]`. -/
def c58_node (k : Nat) : Int :=
  match k with
  | 0 => (-1)
  | 1 => (-1)
  | 2 => (-1)
  | 3 => 2
  | _ => 2

/-- Local jet derivative order `r_k` for jet index `k ∈ [0..4]`. -/
def c58_ord (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | _ => 1

/-- Confluent Hasse–Vandermonde entry `C(j, r_i) · β_i^(j - r_i)`. -/
def c58_vdm (i j : Nat) : Int :=
  let r := c58_ord i
  if j < r then 0
  else ((certBinom j r : Nat) : Int) * c58_pow (c58_node i) (j - r)

/-- Unnormalized exponential-polynomial Wronskian entry `r_c! · C(j, r_c) · β_c^(j - r_c)` at `X = 0`. -/
def c58_wron (j c : Nat) : Int :=
  let r := c58_ord c
  if j < r then 0
  else ((factNat r * certBinom j r : Nat) : Int) * c58_pow (c58_node c) (j - r)

/-- Proposition certified in isolated subprocess `Chunk58`. -/
abbrev Chunk58Stmt : Prop :=
  c58_det 5 c58_vdm = 729 ∧
  c58_det 5 c58_wron = 1458

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk58Stmt`. -/
theorem chunk58_cert : Chunk58Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
