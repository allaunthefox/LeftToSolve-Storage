#!/usr/bin/env python3
"""Exact rational and integer verifier for Erdos Problem #416 (Maier-Pomerance 1988 & Ford 1998).

Target catalog problem: Erdos416.erdos_416.variants.Maier_Pomerance
Upstream commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (FormalConjectures/ErdosProblems/416.lean)

Standards enforced:
- 0 Python `assert` statements (verified by AST self-audit; safe under `python3 -O`)
- 0 `float` literals and 0 `float(...)` calls (pure `int` and `fractions.Fraction`)
- Independent dual-oracle computation of totient image V(x) for 1 <= x <= 5000:
    Oracle 1: Linear prime-factorization sieve up to proved preimage ceiling M_max = 25000
              (with guard verification on (24062, 30000])
    Oracle 2: Rytin-Ford recursive divisor-tree inverse-totient enumerator phi^{-1}(n)
- Exact checks of odd/even totient collapse (phi(m) even for m >= 3), OEIS A002202 / A005277,
  Carmichael multiplicity check (A(n) != 1 for n <= 5000), and Pillai 2-adic totient compression.
- Rigorous outward-rounded rational interval arithmetic enclosing Maier-Pomerance's root rho of F(y) = 1,
  C_1 = 1 / (2 * |log(rho)|) = 0.8178146400836322... in (4/5, 5/6) (width < 10^-15),
  and Ford's (C_1, C_2, C_3) > 0, plus refuting the duplicated-digit typo 0.8178146464... in
  Ford arXiv:1104.3264v2 eq. (1.5).
- 9 corrupted negative controls deterministically rejected.
"""

import ast
from fractions import Fraction
import math
from pathlib import Path
import sys


SCALE_24 = 10**24


class VerificationFailure(RuntimeError):
    """Raised when any exact verification check or negative-control gate fails."""


def require(cond: bool, msg: str, counter: list[int]) -> None:
    if not cond:
        raise VerificationFailure(msg)
    counter[0] += 1


def rat_floor(x: Fraction, denom: int = SCALE_24) -> Fraction:
    """Exact rational lower bound <= x with denominator dividing denom."""
    return Fraction((x.numerator * denom) // x.denominator, denom)


def rat_ceil(x: Fraction, denom: int = SCALE_24) -> Fraction:
    """Exact rational upper bound >= x with denominator dividing denom."""
    return Fraction(-((-x.numerator * denom) // x.denominator), denom)


def self_audit_source(counter: list[int]) -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationFailure(f"Forbidden Python assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationFailure(f"Forbidden float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationFailure(f"Forbidden float() call at line {node.lineno}")
    require(True, "AST self-audit passed (0 assert, 0 float literals, 0 float() calls)", counter)


def sieve_primes_and_totients(limit: int) -> tuple[list[int], list[int], list[int], list[bool]]:
    """Compute primes, Euler phi(m), and omega_odd(m) for 0 <= m <= limit via linear sieve."""
    is_prime = [True] * (limit + 1)
    is_prime[0] = False
    if limit >= 1:
        is_prime[1] = False
    phi = [0] * (limit + 1)
    omega_odd = [0] * (limit + 1)
    if limit >= 1:
        phi[1] = 1
    primes: list[int] = []
    for i in range(2, limit + 1):
        if is_prime[i]:
            primes.append(i)
            phi[i] = i - 1
            omega_odd[i] = 1 if i > 2 else 0
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_prime[ip] = False
            if i % p == 0:
                phi[ip] = phi[i] * p
                omega_odd[ip] = omega_odd[i]
                break
            else:
                phi[ip] = phi[i] * (p - 1)
                omega_odd[ip] = omega_odd[i] + (1 if p > 2 else 0)
    return primes, phi, omega_odd, is_prime


def direct_totient_gcd(m: int) -> int:
    """Direct definition: count k in {1, ..., m} with gcd(k, m) == 1."""
    if m <= 0:
        return 0
    cnt = 0
    for k in range(1, m + 1):
        if math.gcd(k, m) == 1:
            cnt += 1
    return cnt


def is_prime_exact(n: int, is_prime_table: list[bool]) -> bool:
    if n < len(is_prime_table):
        return is_prime_table[n]
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def divisors_of(n: int) -> list[int]:
    small: list[int] = []
    large: list[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + list(reversed(large))


def inverse_totient_divisor_tree(target: int, is_prime_table: list[bool]) -> list[int]:
    """Independent Rytin-Ford divisor-tree enumerator returning sorted {m >= 1 : phi(m) == target}."""
    if target <= 0:
        return []
    divs = divisors_of(target)
    cand_primes: list[int] = []
    for d in divs:
        p = d + 1
        if is_prime_exact(p, is_prime_table):
            cand_primes.append(p)
    cand_primes.sort()

    results: list[int] = []

    def dfs(rem: int, idx: int, acc: int) -> None:
        if rem == 1:
            results.append(acc)
            if idx == 0 and len(cand_primes) > 0 and cand_primes[0] == 2:
                results.append(acc * 2)
            return
        for j in range(idx, len(cand_primes)):
            p = cand_primes[j]
            pm1 = p - 1
            if pm1 > rem:
                break
            if rem % pm1 == 0:
                q = rem // pm1
                p_pow = p
                while True:
                    dfs(q, j + 1, acc * p_pow)
                    if q % p != 0:
                        break
                    q //= p
                    p_pow *= p

    dfs(target, 0, 1)
    results.sort()
    return results


def v2_exact(n: int) -> int:
    if n <= 0:
        raise VerificationFailure("v2_exact requires positive integer")
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def log_ratio_bounds(p: int, q: int, terms: int) -> tuple[Fraction, Fraction]:
    """Rigorous outward-rounded rational enclosure of log(p/q) for integers p > q > 0 via artanh series."""
    if not (p > q > 0 and terms >= 1):
        raise VerificationFailure("Invalid arguments to log_ratio_bounds")
    z = Fraction(p - q, p + q)
    z2 = z * z
    z2_lo = rat_floor(z2)
    z2_hi = rat_ceil(z2)
    if z2_hi >= 1:
        z2_hi = z2
    z_pow_lo = rat_floor(z)
    z_pow_hi = rat_ceil(z)
    partial_lo = Fraction(0)
    partial_hi = Fraction(0)
    for j in range(terms):
        partial_lo = rat_floor(partial_lo + z_pow_lo / (2 * j + 1))
        partial_hi = rat_ceil(partial_hi + z_pow_hi / (2 * j + 1))
        z_pow_lo = rat_floor(z_pow_lo * z2_lo)
        z_pow_hi = rat_ceil(z_pow_hi * z2_hi)
    lo = rat_floor(2 * partial_lo)
    tail = (2 * z_pow_hi) / ((2 * terms + 1) * (1 - z2_hi))
    hi = rat_ceil(2 * partial_hi + tail)
    return lo, hi


def log_fraction_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of log(x) for rational x > 0 by binary shift + artanh series."""
    if x <= 0:
        raise VerificationFailure("log_fraction_bounds requires x > 0")
    k = 0
    reduced = x
    while reduced >= 2:
        reduced /= 2
        k += 1
    while reduced < 1:
        reduced *= 2
        k -= 1
    ln2_lo, ln2_hi = log_ratio_bounds(2, 1, terms + 4)
    if reduced == 1:
        r_lo, r_hi = Fraction(0), Fraction(0)
    else:
        r_lo, r_hi = log_ratio_bounds(reduced.numerator, reduced.denominator, terms + 4)
    if k >= 0:
        return rat_floor(k * ln2_lo + r_lo), rat_ceil(k * ln2_hi + r_hi)
    return rat_floor(k * ln2_hi + r_lo), rat_ceil(k * ln2_lo + r_hi)


def precompute_ak_bounds(max_k: int, terms: int) -> list[tuple[Fraction, Fraction]]:
    """Rigorous outward-rounded rational intervals for a_k = (k+1) log(k+1) - k log(k) - 1."""
    bounds: list[tuple[Fraction, Fraction]] = [(Fraction(0), Fraction(0))]
    log_k_lo = Fraction(0)
    log_k_hi = Fraction(0)
    for k in range(1, max_k + 1):
        step_lo, step_hi = log_ratio_bounds(k + 1, k, terms)
        ak_lo = rat_floor(log_k_lo + (k + 1) * step_lo - 1)
        ak_hi = rat_ceil(log_k_hi + (k + 1) * step_hi - 1)
        bounds.append((ak_lo, ak_hi))
        log_k_lo = rat_floor(log_k_lo + step_lo)
        log_k_hi = rat_ceil(log_k_hi + step_hi)
    return bounds


def eval_F_bounds(y: Fraction, ak_bounds: list[tuple[Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
    """Rigorous outward-rounded rational enclosure of F(y) = sum_{k=1}^infty a_k y^k for y in (0, 1)."""
    if not (Fraction(0) < y < Fraction(1)):
        raise VerificationFailure("eval_F_bounds requires 0 < y < 1")
    max_k = len(ak_bounds) - 1
    lo = Fraction(0)
    hi = Fraction(0)
    y_lo = rat_floor(y)
    y_hi = rat_ceil(y)
    if y_hi >= 1:
        y_hi = y
    y_pow_lo = y_lo
    y_pow_hi = y_hi
    for k in range(1, max_k + 1):
        ak_lo, ak_hi = ak_bounds[k]
        lo = rat_floor(lo + ak_lo * y_pow_lo)
        hi = rat_ceil(hi + ak_hi * y_pow_hi)
        y_pow_lo = rat_floor(y_pow_lo * y_lo)
        y_pow_hi = rat_ceil(y_pow_hi * y_hi)
    one_minus_y = 1 - y_hi
    tail_hi = y_pow_hi * ((max_k + 1) * one_minus_y + y_hi) / (one_minus_y * one_minus_y)
    return lo, rat_ceil(hi + tail_hi)


def eval_F_prime_bounds(y_lo_in: Fraction, y_hi_in: Fraction, ak_bounds: list[tuple[Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
    """Rigorous outward-rounded rational enclosure of F'(y) = sum_{k=1}^infty k * a_k * y^{k-1}."""
    max_k = len(ak_bounds) - 1
    lo = Fraction(0)
    hi = Fraction(0)
    y_lo = rat_floor(y_lo_in)
    y_hi = rat_ceil(y_hi_in)
    ylo_pow = Fraction(1)
    yhi_pow = Fraction(1)
    for k in range(1, max_k + 1):
        ak_lo, ak_hi = ak_bounds[k]
        lo = rat_floor(lo + k * ak_lo * ylo_pow)
        hi = rat_ceil(hi + k * ak_hi * yhi_pow)
        ylo_pow = rat_floor(ylo_pow * y_lo)
        yhi_pow = rat_ceil(yhi_pow * y_hi)
    m = max_k + 1
    omy = 1 - y_hi
    tail_num = yhi_pow * (m * m * omy * omy + (2 * m - 1) * y_hi * omy + 2 * y_hi * y_hi)
    tail_hi = tail_num / (omy * omy * omy)
    return lo, rat_ceil(hi + tail_hi)


def ford_to_mp_error_term(c1: Fraction, c2: Fraction, c3: Fraction, l3: Fraction, l4: Fraction) -> Fraction:
    return (-2 * c1 * l4) / l3 + c1 * (l4 * l4) / (l3 * l3) + c2 / l3 - (c3 * l4) / (l3 * l3)


def run_negative_controls(
    phi_sieve: list[int],
    omega_odd: list[int],
    totient_flags: list[bool],
    ak_bounds: list[tuple[Fraction, Fraction]],
    rho_hi: Fraction,
    c1_lo: Fraction,
    c1_hi: Fraction,
    counter: list[int],
) -> tuple[int, int]:
    """Run 9 corrupted negative controls; every control must be rejected."""
    nc_passed = 0
    nc_total = 9

    # NC1: Truncating preimage sieve at M = X = 5000 instead of proved ceiling 25000 misses totients <= 5000.
    truncated_totients = {phi_sieve[m] for m in range(1, 5001) if 1 <= phi_sieve[m] <= 5000}
    true_V_5000 = sum(1 for n in range(1, 5001) if totient_flags[n])
    if len(truncated_totients) != true_V_5000:
        nc_passed += 1
    else:
        raise VerificationFailure("NC1 failed to detect missing totients under truncated ceiling M=5000")

    # NC2: Using 1 / (2 * log(rho)) without absolute value produces negative C_1 < 0.
    log_rho_lo, _ = log_fraction_bounds(rho_hi, 12)
    signed_c1_hi = Fraction(1, 1) / (2 * log_rho_lo)
    if not (signed_c1_hi > 0):
        nc_passed += 1
    else:
        raise VerificationFailure("NC2 failed to reject sign-flipped 1/(2 log rho) < 0")

    # NC3: Corrupting a_k by omitting '- 1' shifts F(1/2) well above 1, breaking rho > 1/2.
    corrupted_F_half = sum((ak_bounds[k][0] + 1) * (Fraction(1, 2) ** k) for k in range(1, 16))
    if not (corrupted_F_half < 1):
        nc_passed += 1
    else:
        raise VerificationFailure("NC3 failed to reject missing '- 1' in a_k definition")

    # NC4: Claiming every positive even integer <= 100 is a totient fails at minimal even nontotient n = 14.
    all_even_totient = all(totient_flags[2 * j] for j in range(1, 51))
    if not all_even_totient and not totient_flags[14]:
        nc_passed += 1
    else:
        raise VerificationFailure("NC4 failed to reject false universal even-totient claim at n=14")

    # NC5: Claiming an odd integer >= 3 (or phi(m) for m >= 3) can be odd fails parity involution.
    any_odd_totient_ge_3 = any(totient_flags[n] for n in range(3, 5001, 2))
    if not any_odd_totient_ge_3:
        nc_passed += 1
    else:
        raise VerificationFailure("NC5 failed to reject odd totient >= 3")

    # NC6: Overclaiming Pillai valuation v_2(phi(m)) >= omega_odd(m) + 1 without 4 | m fails at m = 3.
    overclaim_holds = all(v2_exact(phi_sieve[m]) >= omega_odd[m] + 1 for m in range(3, 100))
    if not overclaim_holds and v2_exact(phi_sieve[3]) == 1 and omega_odd[3] == 1:
        nc_passed += 1
    else:
        raise VerificationFailure("NC6 failed to reject overclaimed 2-adic valuation bound")

    # NC7: Claiming Maier-Pomerance constant C_1 lies in shifted interval (5/6, 7/8) is refuted by [c1_lo, c1_hi].
    in_shifted_interval = (c1_hi > Fraction(5, 6)) and (c1_lo >= Fraction(5, 6))
    if not in_shifted_interval and c1_hi < Fraction(5, 6):
        nc_passed += 1
    else:
        raise VerificationFailure("NC7 failed to reject shifted interval (5/6, 7/8) for C_1")

    # NC8: Omitting cross term -2 * C_1 * L_4 / L_3 in Ford -> Maier-Pomerance reduction breaks identity.
    c1_t, c2_t, c3_t = Fraction(4, 5), Fraction(11, 5), Fraction(21, 20)
    l3_t, l4_t = Fraction(7, 2), Fraction(5, 4)
    lhs_ford = c1_t * (l3_t - l4_t) ** 2 + c2_t * l3_t - c3_t * l4_t
    bad_err = c1_t * (l4_t * l4_t) / (l3_t * l3_t) + c2_t / l3_t - (c3_t * l4_t) / (l3_t * l3_t)
    rhs_bad = (c1_t + bad_err) * (l3_t * l3_t)
    if lhs_ford != rhs_bad:
        nc_passed += 1
    else:
        raise VerificationFailure("NC8 failed to reject dropped cross-term in Ford -> Maier-Pomerance reduction")

    # NC9: Published decimal typo in Ford arXiv:1104.3264v2 eq. (1.5) ('0.8178146464008...' duplicated '64')
    # is strictly refuted by certified rational upper bound c1_hi < 817814641 / 10^9 < 8178146464 / 10^10.
    ford_typo_lower = Fraction(8178146464, 10**10)
    if c1_hi < ford_typo_lower:
        nc_passed += 1
    else:
        raise VerificationFailure("NC9 failed to refute duplicated-64 typo 0.8178146464... in Ford eq. (1.5)")

    require(nc_passed == nc_total, "All 9 negative controls must be deterministically rejected", counter)
    return nc_passed, nc_total


def main() -> int:
    checks = [0]
    self_audit_source(checks)

    X_MAX = 5000
    M_PROVED_CEILING = 25000
    M_GUARD = 30000

    # 1. Verify elementary preimage ceiling theorem for X_MAX = 5000:
    primorial_totient_6 = (2 - 1) * (3 - 1) * (5 - 1) * (7 - 1) * (11 - 1) * (13 - 1)
    require(primorial_totient_6 == 5760 and primorial_totient_6 > X_MAX, "6-prime totient lower bound > 5000", checks)
    max_ratio_5 = Fraction(2, 1) * Fraction(3, 2) * Fraction(5, 4) * Fraction(7, 6) * Fraction(11, 10)
    require(max_ratio_5 == Fraction(77, 16), "5-prime m/phi(m) ratio equals 77/16", checks)
    exact_preimage_cap = (max_ratio_5.numerator * X_MAX) // max_ratio_5.denominator
    require(exact_preimage_cap == 24062 and exact_preimage_cap < M_PROVED_CEILING, "Preimage ceiling <= 24062 < 25000", checks)

    # 2. Oracle A1 vs A2 on phi(m), plus Gauss divisor-sum identity sum_{d | m} phi(d) = m.
    _, phi_sieve, omega_odd, is_prime_table = sieve_primes_and_totients(M_GUARD)
    for m in range(1, 2501):
        require(phi_sieve[m] == direct_totient_gcd(m), f"GCD vs sieve totient mismatch at m={m}", checks)

    div_phi_sum = [0] * (X_MAX + 1)
    for d in range(1, X_MAX + 1):
        pd = phi_sieve[d]
        for mult in range(d, X_MAX + 1, d):
            div_phi_sum[mult] += pd
    for m in range(1, X_MAX + 1):
        require(div_phi_sum[m] == m, f"Gauss divisor sum identity failed at m={m}", checks)

    # 3. Build complete preimage buckets from sieve up to M_PROVED_CEILING, and verify guard zone (24062, 30000].
    sieve_preimages: list[list[int]] = [[] for _ in range(X_MAX + 1)]
    for m in range(1, M_PROVED_CEILING + 1):
        v = phi_sieve[m]
        if 1 <= v <= X_MAX:
            sieve_preimages[v].append(m)
    for m in range(exact_preimage_cap + 1, M_GUARD + 1):
        require(phi_sieve[m] > X_MAX, f"Unexpected preimage m={m} > 24062 with phi(m)={phi_sieve[m]} <= 5000", checks)

    # 4. Cross-check against independent Rytin-Ford divisor-tree inverse-totient enumerator for all 1 <= n <= 5000.
    totient_flags = [False] * (X_MAX + 1)
    V_table = [0] * (X_MAX + 1)
    running_V = 0
    max_least_preimage = 0
    max_least_preimage_n = 0
    for n in range(1, X_MAX + 1):
        tree_pre = inverse_totient_divisor_tree(n, is_prime_table)
        require(tree_pre == sieve_preimages[n], f"Inverse-totient tree vs sieve mismatch at n={n}", checks)
        require(len(tree_pre) != 1, f"Carmichael multiplicity-1 counterexample found at n={n}", checks)
        is_tot = len(tree_pre) > 0
        totient_flags[n] = is_tot
        if is_tot:
            running_V += 1
            if tree_pre[0] > max_least_preimage:
                max_least_preimage = tree_pre[0]
                max_least_preimage_n = n
        V_table[n] = running_V

    # 5. Parity collapse: phi(1) = phi(2) = 1, phi(m) even for all 3 <= m <= 25000, V(x) <= x//2 + 1.
    require(phi_sieve[1] == 1 and phi_sieve[2] == 1, "phi(1) = phi(2) = 1", checks)
    for m in range(3, M_PROVED_CEILING + 1):
        require((phi_sieve[m] & 1) == 0, f"Odd totient value at m={m} >= 3", checks)

    for x in range(1, X_MAX + 1):
        if x < 14:
            require(V_table[x] == x // 2 + 1, f"Exact parity saturation failed below 14 at x={x}", checks)
        else:
            require(V_table[x] < x // 2 + 1, f"Strict nontotient deficit failed at x={x} >= 14", checks)

    oeis_a002202_le_176 = [
        1, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 28, 30, 32, 36, 40, 42, 44, 46, 48,
        52, 54, 56, 58, 60, 64, 66, 70, 72, 78, 80, 82, 84, 88, 92, 96, 100, 102, 104,
        106, 108, 110, 112, 116, 120, 126, 128, 130, 132, 136, 138, 140, 144, 148, 150,
        156, 160, 162, 164, 166, 168, 172, 176,
    ]
    computed_le_176 = [n for n in range(1, 177) if totient_flags[n]]
    require(computed_le_176 == oeis_a002202_le_176, "OEIS A002202 mismatch on [1, 176]", checks)

    oeis_a005277_le_100 = [14, 26, 34, 38, 50, 62, 68, 74, 76, 86, 90, 94, 98]
    computed_even_nontotients_le_100 = [n for n in range(2, 101, 2) if not totient_flags[n]]
    require(computed_even_nontotients_le_100 == oeis_a005277_le_100, "OEIS A005277 mismatch on [2, 100]", checks)

    # 6. Pillai 2-adic valuation theorem & finite totient-compression bounds.
    few_odd_prime_totients: dict[int, set[int]] = {k: set() for k in (1, 2, 3, 4)}
    for m in range(1, M_PROVED_CEILING + 1):
        pm = phi_sieve[m]
        if m >= 3:
            extra_two = 1 if (m % 4 == 0) else 0
            require(v2_exact(pm) >= omega_odd[m] + extra_two, f"Pillai 2-adic valuation bound failed at m={m}", checks)
        else:
            require(pm == 1 and omega_odd[m] == 0, f"Base case m={m} check", checks)
        if 1 <= pm <= X_MAX:
            for k in (1, 2, 3, 4):
                if omega_odd[m] < k:
                    few_odd_prime_totients[k].add(pm)

    running_few = {k: 0 for k in (1, 2, 3, 4)}
    for x in range(1, X_MAX + 1):
        for k in (1, 2, 3, 4):
            if x in few_odd_prime_totients[k]:
                running_few[k] += 1
            require(V_table[x] <= (x >> k) + running_few[k], f"Pillai compression bound failed at x={x}, k={k}", checks)

    milestones = [10, 50, 100, 500, 1000, 2000, 5000]
    densities = [Fraction(V_table[x], x) for x in milestones]
    for idx in range(len(densities) - 1):
        require(densities[idx] > densities[idx + 1], f"Totient density V(x)/x failed strict decay at {milestones[idx + 1]}", checks)

    # 7. Exact rational interval enclosure of Maier-Pomerance F(y) = 1, rho, C_1, and Ford (C_1, C_2, C_3).
    K_SERIES = 95
    J_LOG = 28
    ak_bounds = precompute_ak_bounds(K_SERIES, J_LOG)
    for k in range(1, K_SERIES + 1):
        ak_lo, ak_hi = ak_bounds[k]
        require(ak_lo > Fraction(1, 2 * k + 1), f"a_{k} lower positivity bound failed", checks)
        require(ak_hi < Fraction(k, 1), f"a_{k} linear upper bound < k failed", checks)
        if k >= 2:
            require(ak_lo > ak_bounds[k - 1][1], f"Strict monotonicity a_{k} > a_{k-1} failed", checks)

    f_half_lo, f_half_hi = eval_F_bounds(Fraction(1, 2), ak_bounds)
    f_27_50_lo, f_27_50_hi = eval_F_bounds(Fraction(27, 50), ak_bounds)
    f_6_11_lo, f_6_11_hi = eval_F_bounds(Fraction(6, 11), ak_bounds)
    require(f_half_hi < f_27_50_lo and f_27_50_hi < 1 and 1 < f_6_11_lo, "Coarse bracket F(1/2) < F(27/50) < 1 < F(6/11)", checks)

    log_11_6_lo, _ = log_ratio_bounds(11, 6, 6)
    _, log_50_27_hi = log_ratio_bounds(50, 27, 6)
    require(log_11_6_lo > Fraction(3, 5) and log_50_27_hi < Fraction(5, 8), "Coarse log bracket (3/5, 5/8)", checks)

    rho_lo = Fraction(27, 50)
    rho_hi = Fraction(6, 11)
    for _ in range(58):
        mid = (rho_lo + rho_hi) / 2
        f_mid_lo, f_mid_hi = eval_F_bounds(mid, ak_bounds)
        if f_mid_hi < 1:
            rho_lo = mid
        elif f_mid_lo > 1:
            rho_hi = mid
        else:
            q1 = (3 * rho_lo + rho_hi) / 4
            q3 = (rho_lo + 3 * rho_hi) / 4
            if eval_F_bounds(q1, ak_bounds)[1] < 1:
                rho_lo = q1
            if eval_F_bounds(q3, ak_bounds)[0] > 1:
                rho_hi = q3
            break

    require(rho_hi - rho_lo < Fraction(1, 10**16), "rho enclosure width < 10^-16", checks)
    rho_digits_15_lo = (rho_lo.numerator * 10**15) // rho_lo.denominator
    rho_digits_15_hi = (rho_hi.numerator * 10**15) // rho_hi.denominator
    require(rho_digits_15_lo == 542598586098471 and rho_digits_15_hi == 542598586098471, "rho matches 0.542598586098471...", checks)

    inv_rho_min = rat_floor(Fraction(1, 1) / rho_hi)
    inv_rho_max = rat_ceil(Fraction(1, 1) / rho_lo)
    log_inv_min_lo, _ = log_ratio_bounds(inv_rho_min.numerator, inv_rho_min.denominator, 34)
    _, log_inv_max_hi = log_ratio_bounds(inv_rho_max.numerator, inv_rho_max.denominator, 34)
    c1_lo = rat_floor(Fraction(1, 1) / (2 * log_inv_max_hi))
    c1_hi = rat_ceil(Fraction(1, 1) / (2 * log_inv_min_lo))

    require(Fraction(4, 5) < c1_lo and c1_lo < c1_hi and c1_hi < Fraction(5, 6), "C_1 strictly enclosed in (4/5, 5/6)", checks)
    require(c1_hi - c1_lo < Fraction(1, 10**15), "C_1 enclosure width < 10^-15", checks)
    c1_digits_15_lo = (c1_lo.numerator * 10**15) // c1_lo.denominator
    c1_digits_15_hi = (c1_hi.numerator * 10**15) // c1_hi.denominator
    require(c1_digits_15_lo == 817814640083632 and c1_digits_15_hi == 817814640083632, "C_1 matches 0.817814640083632...", checks)

    fp_lo, fp_hi = eval_F_prime_bounds(rho_lo, rho_hi, ak_bounds)
    require(Fraction(56977589, 10**7) < fp_lo and fp_hi < Fraction(56977590, 10**7), "F'(rho) matches 5.6977589...", checks)
    log_fp_lo = log_fraction_bounds(fp_lo, 22)[0]
    log_fp_hi = log_fraction_bounds(fp_hi, 22)[1]
    log_2c1_lo = log_fraction_bounds(2 * c1_lo, 22)[0]
    log_2c1_hi = log_fraction_bounds(2 * c1_hi, 22)[1]
    c2_lo = rat_floor(2 * c1_lo * (1 + log_fp_lo - log_2c1_hi) - Fraction(3, 2))
    c2_hi = rat_ceil(2 * c1_hi * (1 + log_fp_hi - log_2c1_lo) - Fraction(3, 2))
    c3_lo = rat_floor(c2_lo + Fraction(1, 2) - 2 * c1_hi)
    c3_hi = rat_ceil(c2_hi + Fraction(1, 2) - 2 * c1_lo)
    require(Fraction(2176968, 10**6) < c2_lo and c2_hi < Fraction(2176969, 10**6), "Ford C_2 = D matches 2.1769687...", checks)
    require(Fraction(1041339, 10**6) < c3_lo and c3_hi < Fraction(1041340, 10**6), "Ford C_3 matches 1.0413394...", checks)
    require(c1_lo > 0 and c2_lo > 0 and c3_lo > 0, "All three Ford constants (C_1, C_2, C_3) > 0", checks)

    # 8. Exact algebraic verification of Ford -> Maier-Pomerance exponent reduction across rational grid:
    for p3 in range(2, 12):
        for p4 in range(-4, 8):
            l3 = Fraction(p3, 3)
            l4 = Fraction(p4, 5)
            err = ford_to_mp_error_term(c1_lo, c2_lo, c3_lo, l3, l4)
            lhs = c1_lo * (l3 - l4) ** 2 + c2_lo * l3 - c3_lo * l4
            rhs = (c1_lo + err) * (l3 * l3)
            require(lhs == rhs, f"Ford -> Maier-Pomerance algebraic reduction failed at ({l3}, {l4})", checks)

    # 9. Adversarial negative controls.
    nc_passed, nc_total = run_negative_controls(
        phi_sieve, omega_odd, totient_flags, ak_bounds, rho_hi, c1_lo, c1_hi, checks
    )

    print("=== Erdos #416 (Maier-Pomerance 1988 / Ford 1998) Exact Verification Summary ===")
    print("Totient count milestones V(x): " + ", ".join(f"V({x})={V_table[x]}" for x in milestones))
    print(
        f"Maximal least preimage for totients <= {X_MAX}: "
        f"min(phi^-1({max_least_preimage_n})) = {max_least_preimage} (<= proved cap {exact_preimage_cap})"
    )
    print(f"Maier-Pomerance root rho floor(10^15 * rho) = {rho_digits_15_lo} (rho in (27/50, 6/11))")
    print(f"Maier-Pomerance constant C_1 floor(10^15 * C_1) = {c1_digits_15_lo} (C_1 in (4/5, 5/6))")
    print(
        "Ford constants positivity certified: "
        "C_1 in (817814640083632/10^15, 817814640083633/10^15), "
        "C_2 in (2176968/10^6, 2176969/10^6), "
        "C_3 in (1041339/10^6, 1041340/10^6)"
    )
    print(f"Exact positive checks passed: {checks[0]}")
    print(f"Corrupted negative controls rejected: {nc_passed}/{nc_total}")
    print("VERDICT: FINITE_VERIFIED (exact int + Fraction arithmetic; 0 assert; 0 float)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
