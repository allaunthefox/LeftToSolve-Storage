#!/usr/bin/env python3
"""Exact arithmetic falsification and verification suite for Erdos Problem 402
(Graham's 1970 Greatest Common Divisor Theorem, Balasubramanian-Soundararajan 1996).

Strict verification invariants:
  - Zero Python assertion statements (explicit RuntimeError gates under -O).
  - Zero floating-point literals, calls, or true-division operators.
  - Exact int and fractions.Fraction arithmetic throughout.
  - Deterministic, byte-identical output under `python3 -B` and `python3 -B -O`.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_GATE_FAILED: {msg}")


def set_gcd(seq: tuple[int, ...]) -> int:
    g = 0
    for x in seq:
        g = gcd(g, x)
    return g


def set_lcm(seq: tuple[int, ...]) -> int:
    val = 1
    for x in seq:
        val = lcm(val, x)
    return val


def dual_set(seq: tuple[int, ...]) -> tuple[int, ...]:
    big_l = set_lcm(seq)
    return tuple(sorted(big_l // x for x in seq))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors(n: int) -> list[int]:
    out: list[int] = []
    val = n
    d = 2
    while d * d <= val:
        if val % d == 0:
            out.append(d)
            while val % d == 0:
                val //= d
        d += 1
    if val > 1:
        out.append(val)
    return out


def is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def ord_compl(p: int, a: int) -> int:
    val = a
    while val > 0 and val % p == 0:
        val //= p
    return val


def max_graham_ratio(seq: tuple[int, ...]) -> Fraction:
    best = Fraction(0, 1)
    for a in seq:
        for b in seq:
            g = gcd(a, b)
            if g > 0:
                q = Fraction(a, g)
                if q > best:
                    best = q
    return best


def has_graham_witness_q(seq: tuple[int, ...]) -> bool:
    n = len(seq)
    for a in seq:
        rhs = Fraction(a, n)
        for b in seq:
            if Fraction(gcd(a, b), 1) <= rhs:
                return True
    return False


def has_graham_witness_nat_floor(seq: tuple[int, ...]) -> bool:
    n = len(seq)
    for a in seq:
        rhs = a // n
        for b in seq:
            if gcd(a, b) <= rhs:
                return True
    return False


def has_graham_witness_cleared(seq: tuple[int, ...]) -> bool:
    n = len(seq)
    for a in seq:
        for b in seq:
            if gcd(a, b) * n <= a:
                return True
    return False


def is_primitive_equality_set(seq: tuple[int, ...]) -> bool:
    n = len(seq)
    icc = tuple(range(1, n + 1))
    if seq == icc:
        return True
    big_l = set_lcm(icc)
    dual_icc = tuple(sorted(big_l // k for k in icc))
    if seq == dual_icc:
        return True
    if seq == (2, 3, 4, 6):
        return True
    return False


def run_exhaustive_small_sets_and_coercions() -> tuple[int, int]:
    """Exhaustively check all 2^14 - 1 = 16,383 nonempty subsets of {1..14}."""
    checks = 0
    floor_reverse_divergences = 0

    # 1. Pairwise 3-way equivalence on all nonempty subsets of {1..10} (1,023 sets)
    universe_10 = tuple(range(1, 11))
    for k in range(1, 11):
        for comb in combinations(universe_10, k):
            n = len(comb)
            for a in comb:
                q_rhs = Fraction(a, n)
                f_rhs = a // n
                for b in comb:
                    g = gcd(a, b)
                    c_q = Fraction(g, 1) <= q_rhs
                    c_f = g <= f_rhs
                    c_m = g * n <= a
                    require(
                        c_q == c_f and c_f == c_m,
                        f"3-way coercion mismatch at A={comb}, a={a}, b={b}",
                    )
                    checks += 1

    # 2. All 16,383 nonempty subsets of {1..14}: Graham bound + BS96 equality theorem
    universe_14 = tuple(range(1, 15))
    for k in range(1, 15):
        for comb in combinations(universe_14, k):
            n = len(comb)
            wq = has_graham_witness_q(comb)
            wf = has_graham_witness_nat_floor(comb)
            wm = has_graham_witness_cleared(comb)
            require(wq and wf and wm, f"Graham witness missing on A={comb}")
            checks += 3

            if set_gcd(comb) == 1:
                eq_q = all(
                    Fraction(a, n) <= Fraction(gcd(a, b), 1)
                    for a in comb
                    for b in comb
                )
                expected_eq = is_primitive_equality_set(comb)
                require(
                    eq_q == expected_eq,
                    f"BS96 equality classification mismatch on A={comb}: got {eq_q}, expected {expected_eq}",
                )
                checks += 1

                eq_floor = all(
                    (a // n) <= gcd(a, b) for a in comb for b in comb
                )
                if eq_floor and not eq_q:
                    floor_reverse_divergences += 1
                checks += 1

    require(
        floor_reverse_divergences > 0,
        "Expected truncated N-floor reverse inequality to diverge from exact Q-division",
    )
    return checks, floor_reverse_divergences


def run_marica_schonheim_and_structural_oracles() -> int:
    """Independent verification of Marica-Schonheim, Winterle, Szemeredi, Boyle, and duality."""
    checks = 0

    # 1. Exhaustive Marica-Schonheim theorem on all 2^16 - 1 = 65,535 nonempty families over {0,1,2,3}
    for mask in range(1, 1 << 16):
        members = [s for s in range(16) if (mask >> s) & 1]
        diffs = {x & (~y) for x in members for y in members}
        require(
            len(diffs) >= len(members),
            f"Marica-Schonheim failed on family mask {mask}",
        )
        checks += 1

    # 2. GCD-scaling invariance and LCM-duality invariance on structured & extremal sets
    structured_sets = [
        (1, 2, 3, 4, 5),
        (2, 3, 4, 6),
        (6, 10, 15),
        (12, 18, 20, 30),
        (3, 4, 6, 12),
        (2, 3, 4, 6, 8, 9, 10, 12, 18),
        (6, 10, 14, 15, 21, 35),
    ]
    for base in structured_sets:
        g_base = max_graham_ratio(base)
        require(
            g_base >= Fraction(len(base), 1),
            f"Graham ratio < |A| on {base}",
        )
        dual = dual_set(base)
        g_dual = max_graham_ratio(dual)
        require(
            g_base == g_dual and len(dual) == len(base),
            f"Dual ratio mismatch on {base} vs {dual}",
        )
        checks += 2
        for scale in (1, 2, 7, 15):
            scaled = tuple(scale * x for x in base)
            require(
                max_graham_ratio(scaled) == g_base,
                f"Scaling invariance failed for scale={scale}, base={base}",
            )
            checks += 1

    # Verify {2, 3, 4, 6} is self-dual with exact ratio 4; {6, 10, 15} -> 5 (>3); {12, 18, 20, 30} -> 10 (>4)
    require(
        dual_set((2, 3, 4, 6)) == (2, 3, 4, 6)
        and max_graham_ratio((2, 3, 4, 6)) == Fraction(4, 1),
        "Self-duality check failed on (2, 3, 4, 6)",
    )
    require(
        max_graham_ratio((6, 10, 15)) == Fraction(5, 1)
        and max_graham_ratio((12, 18, 20, 30)) == Fraction(10, 1),
        "Ratio check failed on (6, 10, 15) / (12, 18, 20, 30)",
    )
    checks += 2

    # 3. Winterle residue-class surplus vs deficit invariant across all 4 <= n <= 60, 2*p <= n
    for n in range(4, 61):
        for p in range(2, n):
            if not is_prime(p) or 2 * p > n:
                continue
            for r in range(1, p):
                cr = list(range(r, n, p))
                require(len(cr) >= 2, f"Expected |C_r| >= 2 for n={n}, p={p}, r={r}")
                for j in range(len(cr) - 1):
                    require(
                        gcd(cr[j], cr[j + 1]) == 1,
                        f"Adjacent residue elements not coprime: {cr[j]}, {cr[j+1]}",
                    )
                    checks += 1
                if len(cr) % 2 == 1:
                    evens = [cr[2 * idx] for idx in range(len(cr) // 2 + 1)]
                    all_surplus = True
                    for u in evens:
                        tu = u
                        while tu * p <= n - 1:
                            tu *= p
                        if not all(p * tu < n * gcd(u, y) for y in evens):
                            all_surplus = False
                            break
                    require(
                        not all_surplus,
                        f"Winterle residue-class surplus overflow at n={n}, p={p}, r={r}",
                    )
                    checks += 1

    # 4. Szemeredi prime-cardinality p-free modular coloring oracle
    prime_card_sets = [
        (4, 6, 9, 10, 15),
        (6, 10, 12, 15, 18, 20, 30),
        (8, 12, 18, 20, 27, 30, 45),
        (12, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90),
    ]
    for seq in prime_card_sets:
        p = len(seq)
        require(is_prime(p), f"Expected prime cardinality for {seq}")
        residues: dict[int, int] = {}
        collision_pair = None
        for a in seq:
            res = ord_compl(p, a) % p
            require(1 <= res < p, f"Invalid p-free residue {res} for p={p}, a={a}")
            if res in residues:
                collision_pair = (residues[res], a)
                break
            residues[res] = a
        require(collision_pair is not None, f"Pigeonhole collision missing on {seq}")
        x_val, y_val = collision_pair
        require(
            x_val >= p * gcd(x_val, y_val) or y_val >= p * gcd(x_val, y_val),
            f"Szemeredi collision pair ({x_val}, {y_val}) failed Graham bound for p={p}",
        )
        checks += 2

    # 5. Deep smooth, prime-free, non-squarefree, composite-cardinality sets (BS96 H3 regime)
    smooth_composite_sets = [
        (4, 6, 8, 9, 12, 16, 18, 24),
        (4, 6, 8, 9, 12, 18, 24, 27, 36),
        (4, 6, 8, 9, 12, 16, 18, 24, 27, 36),
        (4, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36),
        (4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25, 30, 36, 45),
    ]
    for seq in smooth_composite_sets:
        n = len(seq)
        require(not is_prime(n), f"Expected composite length for {seq}")
        require(set_gcd(seq) == 1, f"Expected primitive set for {seq}")
        require(all(not is_prime(x) for x in seq), f"Expected prime-free set for {seq}")
        require(not all(is_squarefree(x) for x in seq), f"Expected non-squarefree set for {seq}")
        require(
            all(2 * pf < n for x in seq for pf in prime_factors(x)),
            f"Expected (n/2)-smooth set for {seq}",
        )
        require(has_graham_witness_q(seq), f"Graham failed on smooth composite set {seq}")
        checks += 6

    return checks


def run_negative_controls() -> int:
    """Execute 8 adversarial negative controls; every corrupted claim MUST fail."""
    nc_passed = 0

    # NC1: 0 in A boundary failure
    a_zero_singleton = (0,)
    sup_singleton = max(
        (x // gcd(x, y) if gcd(x, y) > 0 else 0)
        for x in a_zero_singleton
        for y in a_zero_singleton
    )
    require(sup_singleton < len(a_zero_singleton), "NC1a failed to reject A=(0,)")
    a_zero_pair = (0, 2)
    distinct_ok = any(
        Fraction(gcd(x, y), 1) <= Fraction(x, len(a_zero_pair))
        for x in a_zero_pair
        for y in a_zero_pair
        if x != y
    )
    require(not distinct_ok, "NC1b failed to reject distinct-pair bound on A=(0, 2)")
    nc_passed += 1

    # NC2: Strict `<` vs `<=` falsified across all 3 equality families (and scaled versions)
    equality_witnesses = [
        (1, 2, 3, 4),
        (2, 3, 6),
        (10, 15, 30),
        (3, 4, 6, 12),
        (2, 3, 4, 6),
        (12, 18, 24, 36),
    ]
    for eq_set in equality_witnesses:
        n = len(eq_set)
        strict_lt_exists = any(
            Fraction(gcd(a, b), 1) < Fraction(a, n) for a in eq_set for b in eq_set
        )
        require(
            not strict_lt_exists,
            f"NC2 failed: strict `<` unexpectedly held on equality set {eq_set}",
        )
    nc_passed += 1

    # NC3: Truncated N-floor vs Q-exact divergence on equality characterization
    for decoy in ((2, 3), (3, 4, 6)):
        n = len(decoy)
        require(set_gcd(decoy) == 1, f"Expected gcd=1 on {decoy}")
        floor_all_le = all((a // n) <= gcd(a, b) for a in decoy for b in decoy)
        exact_all_le = all(
            Fraction(a, n) <= Fraction(gcd(a, b), 1) for a in decoy for b in decoy
        )
        require(
            floor_all_le and (not exact_all_le) and (not is_primitive_equality_set(decoy)),
            f"NC3 failed to separate N-floor from Q-exact on {decoy}",
        )
    nc_passed += 1

    # NC4: False strengthening `a = max(A)` always witnesses gcd(a, b) <= a / |A|
    sporadic = (2, 3, 4, 6)
    m_max = max(sporadic)
    max_witnesses = any(
        Fraction(gcd(m_max, b), 1) <= Fraction(m_max, len(sporadic))
        for b in sporadic
    )
    require(
        not max_witnesses,
        "NC4 failed: max(A)=6 unexpectedly witnessed Graham bound on (2, 3, 4, 6)",
    )
    nc_passed += 1

    # NC5: False symmetric strengthening `gcd(a, b) <= min(a, b) / |A|`
    sym_decoy = (1, 2)
    sym_witnesses = any(
        Fraction(gcd(a, b), 1) <= Fraction(min(a, b), len(sym_decoy))
        for a in sym_decoy
        for b in sym_decoy
    )
    require(not sym_witnesses, "NC5 failed: symmetric min(a,b) bound unexpectedly passed")
    nc_passed += 1

    # NC6: Live LeftToSolve false-step reproductions (Issues #158922 and #161974 on R1.H2.R1)
    r1_h2_r1_h1_ce = (1, 2, 4, 8, 16)
    diag_ok = any(
        Fraction(gcd(a, a), 1) <= Fraction(a, len(r1_h2_r1_h1_ce))
        for a in r1_h2_r1_h1_ce
    )
    require(not diag_ok, "NC6a failed to refute R1.H2.R1.H1 on (1, 2, 4, 8, 16)")
    r1_h2_r1_h2_ce = (1,)
    offdiag_ok = any(
        Fraction(gcd(a, b), 1) <= Fraction(a, len(r1_h2_r1_h2_ce))
        for a in r1_h2_r1_h2_ce
        for b in r1_h2_r1_h2_ce
        if a != b
    )
    require(not offdiag_ok, "NC6b failed to refute R1.H2.R1.H2 on (1,)")
    nc_passed += 1

    # NC7: Strong-Graham f(10) = 0 counterexample (Balasubramanian-Soundararajan / Ford 2004)
    ford_f10_ce = (2, 3, 4, 6, 8, 9, 10, 12, 18)
    ford_dual = dual_set(ford_f10_ce)
    require(
        len(ford_f10_ce) == 9
        and set_gcd(ford_f10_ce) == 1
        and max_graham_ratio(ford_f10_ce) == Fraction(10, 1)
        and max(ford_f10_ce) == 18 > 10
        and max(ford_dual) == 180 > 10,
        "NC7 failed on Ford f(10)=0 strong-Graham counterexample",
    )
    nc_passed += 1

    # NC8: Dropping Finset/Nodup distinctness (multiset [2, 2])
    dup_list = [2, 2]
    dup_ok = any(
        Fraction(gcd(a, b), 1) <= Fraction(a, len(dup_list))
        for a in dup_list
        for b in dup_list
    )
    require(not dup_ok, "NC8 failed: duplicate multiset [2, 2] unexpectedly passed")
    nc_passed += 1

    return nc_passed


def main() -> int:
    c_small, floor_divs = run_exhaustive_small_sets_and_coercions()
    c_struct = run_marica_schonheim_and_structural_oracles()
    nc_count = run_negative_controls()
    total_checks = c_small + c_struct + nc_count

    print("ERDOS_402_GRAHAM_VERIFIER_V1")
    print(f"EXHAUSTIVE_SMALL_AND_COERCION_CHECKS={c_small}")
    print(f"NAT_FLOOR_REVERSE_DIVERGENCE_WITNESSES_LE_14={floor_divs}")
    print(f"STRUCTURAL_AND_COMBINATORIAL_CHECKS={c_struct}")
    print(f"NEGATIVE_CONTROLS_REJECTED={nc_count}/8")
    print(f"TOTAL_EXACT_CHECKS={total_checks}")
    print("VERDICT=FINITE_VERIFIED_AND_NEGATIVE_CONTROLS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
