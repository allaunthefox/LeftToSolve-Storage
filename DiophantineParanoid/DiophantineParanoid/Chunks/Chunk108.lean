/-!
# Hot-Loaded Isolated Certificate Module `Chunk108`

Process-isolated kernel certificate row `108` (`0` axioms):
Sprint 25 diameter-`600` `105`-tuple `maynardH105` admissibility across primes `[2, 3, 5, 7, 11, 13, 17]`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

/-- Explicit diameter-`600` admissible `105`-tuple `maynardH105`. -/
def c108_H105 : List Nat := [0, 4, 6, 10, 12, 22, 24, 36, 40, 42, 46, 54, 60, 64, 66, 76, 82, 84, 90, 94, 102, 106, 112, 124, 126, 130, 132, 136, 144, 150, 160, 166, 180, 186, 190, 192, 196, 202, 214, 216, 220, 232, 234, 244, 246, 264, 270, 274, 276, 280, 292, 300, 306, 312, 322, 334, 336, 340, 342, 346, 354, 364, 370, 372, 376, 384, 390, 396, 402, 406, 412, 414, 420, 424, 430, 432, 442, 444, 454, 456, 462, 466, 474, 480, 484, 490, 496, 502, 504, 510, 516, 522, 526, 540, 544, 546, 550, 556, 570, 574, 582, 586, 592, 594, 600]

/-- Check whether residue `r (mod p)` is omitted by `H`. -/
def c108_omitsRes (p r : Nat) : List Nat → Bool
  | [] => true
  | h :: hs => (!(Nat.beq (h % p) r)) && c108_omitsRes p r hs

/-- Check whether `H` omits at least one residue `r < u (mod p)` (`|H mod p| < p`). -/
def c108_omitsSome (p : Nat) (H : List Nat) : Nat → Bool
  | 0 => false
  | r + 1 => (c108_omitsRes p r H) || (c108_omitsSome p H r)

/-- Check admissibility `|H mod p| < p` across a batch of primes. -/
def c108_admissibleOn (H : List Nat) : List Nat → Bool
  | [] => true
  | q :: qs => (c108_omitsSome q H q) && (c108_admissibleOn H qs)

/-- Check strict monotonicity `h_0 < h_1 < ... < h_{104}`. -/
def c108_strictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (Nat.blt a b) && (c108_strictInc (b :: rest))

/-- Proposition certified in isolated subprocess `Chunk108`. -/
abbrev Chunk108Stmt : Prop :=
  Nat.beq c108_H105.length 105 = true ∧
  c108_strictInc c108_H105 = true ∧
  Nat.beq (c108_H105.getLastD 0 - c108_H105.headD 0) 600 = true ∧
  c108_admissibleOn c108_H105 [2, 3, 5, 7, 11, 13, 17] = true ∧
  c108_omitsSome 3 [0, 2, 4] 3 = false

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk108Stmt`. -/
theorem chunk108_cert : Chunk108Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
