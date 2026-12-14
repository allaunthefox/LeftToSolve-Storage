import DiophantineParanoid.Core.RatAlgebra
import DiophantineParanoid.Core.Places
import DiophantineParanoid.Core.WeilHeight
import DiophantineParanoid.Metric.ChungErdos
import DiophantineParanoid.Diophantine.DirichletKhinchin
import DiophantineParanoid.Diophantine.MassTransference
import DiophantineParanoid.Transcendental.SiegelLemma
import DiophantineParanoid.Transcendental.ZeroEstimate
import DiophantineParanoid.Cert.IntervalTrans
import DiophantineParanoid.Transcendental.MahlerKoksma
import DiophantineParanoid.Transcendental.BombieriVaaler
import DiophantineParanoid.Transcendental.LeVequeU2
import DiophantineParanoid.Transcendental.LaurentSixExp
import DiophantineParanoid.Transcendental.PadeIndependence
import DiophantineParanoid.Transcendental.ExteriorCauchyBinet
import DiophantineParanoid.Transcendental.LeVequeGeneralUm
import DiophantineParanoid.Transcendental.AperyZeta3Kernel
import DiophantineParanoid.Transcendental.WronskianMultiplicity
import DiophantineParanoid.Transcendental.NesterenkoBallRivoal
import DiophantineParanoid.Transcendental.RothWronskianIndex
import DiophantineParanoid.Transcendental.BakerMultiLog
import DiophantineParanoid.Transcendental.HermiteMahlerS
import DiophantineParanoid.Analytic.SelbergMaynardSieve
import DiophantineParanoid.Chunks.Assembly

/-!
# `DiophantineParanoid` (`v0.5.0`) — Umbrella Module (Sprints 1 through 26)

Imports all twenty-six paranoid-verified zero-Mathlib (`Init`-only) Lean 4 formalization sprints in
Transcendental Number Theory, Diophantine Approximation, Exterior Compound Linear Algebra, Mahler
`A/S/T/U` Classification (`e^r ∈ S`, `S ≠ ∅`, `U_m ≠ ∅` for all `m ≥ 1`), Apéry's Irrationality of
`ζ(3)`, Nesterenko's Linear Independence Criterion & Ball–Rivoal Odd-Zeta Integrality, Roth's
Bivariate Wronskian Index Engine, Ultrametric `p`-adic LTE & Baker–Wüstholz Multi-Logarithm Descent,
Selberg's `Λ²` Sieve & Maynard–Tao Bounded Prime Gaps (`k = 105`, diameter `600`, `M_{105} > 4.002069 > 4`),
and Process-Isolated 128-Chunk Certificate Containment (`129` strict `[]`-axiom theorems).
-/
