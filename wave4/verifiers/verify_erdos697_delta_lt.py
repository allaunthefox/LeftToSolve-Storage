#!/usr/bin/env python3
"""Exact rational and periodic-LCM audit verifier for Erdos697.erdos_697.variants.delta_lt.

Target statement (google-deepmind/formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53):
  theorem erdos_697.variants.delta_lt (m : Nat) (alpha : Real) (hm : 0 < m) :
      delta m alpha < (m ^ alpha + 1) / m

Invariants enforced:
  - Zero Python assert statements (safe under python3 -O).
  - Zero floating-point literals or floating-point operations (exact int and fractions.Fraction only).
  - Byte-identical deterministic stdout under `python3 -B` and `python3 -B -O`.
  - Independent exact routes (periodic residue sieve, pruned LCM inclusion-exclusion,
    integer root bisection vs rational Taylor-series exp/log interval arithmetic,
    and telescoping exponential upper bounds) plus 8 corrupted negative controls.
"""

from fractions import Fraction
import math
import sys

ROUND_DENOM = 10 ** 24


class VerificationFailure(RuntimeError):
    """Raised when any positive verification gate fails or a negative control is not rejected."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationFailure(message)


def rat_floor(x: Fraction, denom: int = ROUND_DENOM) -> Fraction:
    return Fraction((x.numerator * denom) // x.denominator, denom)


def rat_ceil(x: Fraction, denom: int = ROUND_DENOM) -> Fraction:
    num = -((-x.numerator * denom) // x.denominator)
    return Fraction(num, denom)


def pow_interval_pos(lo: Fraction, hi: Fraction, exp_n: int, denom: int = ROUND_DENOM) -> tuple[Fraction, Fraction]:
    """Outward-rounded exact rational bracket for [lo^exp_n, hi^exp_n] with bounded denominator."""
    require(lo > 0 and lo <= hi and exp_n >= 0, "Invalid pow_interval_pos arguments")
    if exp_n == 0:
        return Fraction(1, 1), Fraction(1, 1)
    res_lo = Fraction(1, 1)
    res_hi = Fraction(1, 1)
    base_lo = lo
    base_hi = hi
    n = exp_n
    while n > 0:
        if n & 1:
            res_lo = rat_floor(res_lo * base_lo, denom)
            res_hi = rat_ceil(res_hi * base_hi, denom)
        n >>= 1
        if n > 0:
            base_lo = rat_floor(base_lo * base_lo, denom)
            base_hi = rat_ceil(base_hi * base_hi, denom)
    return res_lo, res_hi


def int_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return (a // math.gcd(a, b)) * b


def list_lcm(values: list[int]) -> int:
    acc = 1
    for v in values:
        acc = int_lcm(acc, v)
    return acc


def prog_divisors(m: int, k_max: int) -> list[int]:
    require(m > 0, "prog_divisors requires m > 0")
    return [k * m + 1 for k in range(1, k_max + 1)]


def minimal_divisors(divisors: list[int]) -> list[int]:
    ordered = sorted(set(divisors))
    kept: list[int] = []
    for d in ordered:
        if not any(d % prev == 0 for prev in kept):
            kept.append(d)
    return kept


def delta_periodic_sieve(divisors: list[int], lcm_cap: int = 120000) -> Fraction:
    """Route A: Direct residue-class count over one full period [0, L)."""
    if not divisors:
        return Fraction(0, 1)
    period = list_lcm(divisors)
    require(0 < period <= lcm_cap, f"Period {period} exceeds sieve cap {lcm_cap}")
    reduced = minimal_divisors(divisors)
    hits = 0
    for n in range(period):
        for d in reduced:
            if n % d == 0:
                hits += 1
                break
    return Fraction(hits, period)


def delta_inclusion_exclusion(divisors: list[int]) -> Fraction:
    """Route B: Exact recursive inclusion-exclusion using integer LCM weights over list_lcm."""
    reduced = minimal_divisors(divisors)
    n_len = len(reduced)
    if n_len == 0:
        return Fraction(0, 1)
    master_lcm = list_lcm(reduced)

    def dfs(idx: int, cur_lcm: int, sign: int) -> int:
        total_num = 0
        for j in range(idx, n_len):
            nxt_lcm = int_lcm(cur_lcm, reduced[j])
            total_num += sign * (master_lcm // nxt_lcm)
            if j + 1 < n_len:
                total_num += dfs(j + 1, nxt_lcm, -sign)
        return total_num

    return Fraction(dfs(0, 1, 1), master_lcm)


def delta_corrupted_unsigned_sum(divisors: list[int]) -> Fraction:
    """Decoy for NC7: replaces alternating sign (-1)^(|J|-1) by +1 on singleton terms."""
    return sum((Fraction(1, d) for d in divisors), Fraction(0, 1))


def delta_corrupted_product_ie(divisors: list[int]) -> Fraction:
    """Decoy for NC8: falsely assumes divisors d == 1 (mod m) are pairwise coprime (prod vs lcm)."""
    if not divisors:
        return Fraction(0, 1)
    n_len = len(divisors)
    master_prod = 1
    for d in divisors:
        master_prod *= d

    def dfs_prod(idx: int, cur_prod: int, sign: int) -> int:
        total_num = 0
        for j in range(idx, n_len):
            nxt_prod = cur_prod * divisors[j]
            total_num += sign * (master_prod // nxt_prod)
            if j + 1 < n_len:
                total_num += dfs_prod(j + 1, nxt_prod, -sign)
        return total_num

    return Fraction(dfs_prod(0, 1, 1), master_prod)


def harmonic_prog_sum(m: int, k_max: int) -> Fraction:
    require(k_max <= 1000, f"harmonic_prog_sum called with excessive k_max={k_max}")
    return sum((Fraction(1, k * m + 1) for k in range(1, k_max + 1)), Fraction(0, 1))


def unit_exp_bounds(v: Fraction, n_terms: int = 16) -> tuple[Fraction, Fraction]:
    """Exact rational Taylor bracket for exp(v) on 0 <= v <= 1."""
    require(Fraction(0, 1) <= v <= Fraction(1, 1), "unit_exp_bounds requires 0 <= v <= 1")
    if v == 0:
        return Fraction(1, 1), Fraction(1, 1)
    v_lo = rat_floor(v, ROUND_DENOM)
    v_hi = rat_ceil(v, ROUND_DENOM)

    partial_lo = Fraction(1, 1)
    term_lo = Fraction(1, 1)
    for j in range(1, n_terms + 1):
        term_lo = rat_floor((term_lo * v_lo) / j, ROUND_DENOM)
        partial_lo += term_lo
    lo_exact_linear = Fraction(1, 1) + v if v.denominator <= (10 ** 30) else rat_floor(Fraction(1, 1) + v, ROUND_DENOM)
    lo_out = max(rat_floor(partial_lo, ROUND_DENOM), lo_exact_linear)

    partial_hi = Fraction(1, 1)
    term_hi = Fraction(1, 1)
    for j in range(1, n_terms + 1):
        term_hi = rat_ceil((term_hi * v_hi) / j, ROUND_DENOM)
        partial_hi += term_hi
    rem_hi = rat_ceil(2 * (term_hi * v_hi) / (n_terms + 1), ROUND_DENOM)
    return lo_out, rat_ceil(partial_hi + rem_hi, ROUND_DENOM)


E_UNIT_LO, E_UNIT_HI = unit_exp_bounds(Fraction(1, 1), 22)


def exp_interval_real(x_lo: Fraction, x_hi: Fraction, terms: int = 16) -> tuple[Fraction, Fraction]:
    """Outward-rounded exact rational bracket enclosing exp([x_lo, x_hi]) for any rational x_lo <= x_hi."""
    require(x_lo <= x_hi, "exp_interval_real requires x_lo <= x_hi")

    def single_side(x: Fraction, is_upper: bool) -> Fraction:
        if x == 0:
            return Fraction(1, 1)
        if x > 0:
            q = x.numerator // x.denominator
            u = x - Fraction(q, 1)
            u_lo, u_hi = unit_exp_bounds(u, terms)
            if q == 0:
                return u_hi if is_upper else u_lo
            p_lo, p_hi = pow_interval_pos(E_UNIT_LO, E_UNIT_HI, q, ROUND_DENOM)
            if is_upper:
                return rat_ceil(p_hi * u_hi, ROUND_DENOM)
            return rat_floor(p_lo * u_lo, ROUND_DENOM)
        neg_x = -x
        q = neg_x.numerator // neg_x.denominator
        u = neg_x - Fraction(q, 1)
        u_lo, u_hi = unit_exp_bounds(u, terms)
        p_lo, p_hi = pow_interval_pos(E_UNIT_LO, E_UNIT_HI, q, ROUND_DENOM)
        denom_lo = rat_floor(p_lo * u_lo, ROUND_DENOM)
        denom_hi = rat_ceil(p_hi * u_hi, ROUND_DENOM)
        if is_upper:
            return rat_ceil(Fraction(1, 1) / denom_lo, ROUND_DENOM)
        return rat_floor(Fraction(1, 1) / denom_hi, ROUND_DENOM)

    return single_side(x_lo, False), single_side(x_hi, True)


def ln_reduced_interval(x: Fraction, terms: int = 18) -> tuple[Fraction, Fraction]:
    """Exact rational bracket for ln(x) when 1 <= x <= 2 via t = (x - 1) / (x + 1) in [0, 1/3]."""
    require(Fraction(1, 1) <= x <= Fraction(2, 1), "ln_reduced_interval requires 1 <= x <= 2")
    if x == 1:
        return Fraction(0, 1), Fraction(0, 1)
    t = (x - 1) / (x + 1)
    t2_lo = rat_floor(t * t, ROUND_DENOM)
    t2_hi = rat_ceil(t * t, ROUND_DENOM)
    p_lo = rat_floor(t, ROUND_DENOM)
    p_hi = rat_ceil(t, ROUND_DENOM)
    sum_lo = Fraction(0, 1)
    sum_hi = Fraction(0, 1)
    for j in range(terms):
        sum_lo += rat_floor(p_lo / (2 * j + 1), ROUND_DENOM)
        sum_hi += rat_ceil(p_hi / (2 * j + 1), ROUND_DENOM)
        p_lo = rat_floor(p_lo * t2_lo, ROUND_DENOM)
        p_hi = rat_ceil(p_hi * t2_hi, ROUND_DENOM)
    lo = rat_floor(2 * sum_lo, ROUND_DENOM)
    tail_hi = rat_ceil(Fraction(9, 4) * p_hi / (2 * terms + 1), ROUND_DENOM)
    hi = rat_ceil(2 * sum_hi + tail_hi, ROUND_DENOM)
    return lo, hi


LN2_LO, LN2_HI = ln_reduced_interval(Fraction(2, 1), 22)


def ln_pos_rat_interval(val: Fraction) -> tuple[Fraction, Fraction]:
    """Exact rational bracket for ln(val) for any rational val >= 1."""
    require(val >= 1, "ln_pos_rat_interval requires val >= 1")
    if val == 1:
        return Fraction(0, 1), Fraction(0, 1)
    floor_v = val.numerator // val.denominator
    k = floor_v.bit_length() - 1
    rem = val / (1 << k)
    if rem > Fraction(2, 1):
        k += 1
        rem = val / (1 << k)
    r_lo, r_hi = ln_reduced_interval(rem, 18)
    return k * LN2_LO + r_lo, k * LN2_HI + r_hi


def harmonic_prog_certified_upper(m: int, k_hi: int) -> Fraction:
    """Certified exact rational upper bound on sum_{k=1}^{k_hi} 1 / (k*m + 1) in O(min(k_hi, 200))."""
    if k_hi <= 200:
        return harmonic_prog_sum(m, k_hi)
    head = harmonic_prog_sum(m, 200)
    ratio = Fraction(k_hi * m + 1, 200 * m + 1)
    _, ln_tail_hi = ln_pos_rat_interval(ratio)
    return head + rat_ceil(ln_tail_hi / m, ROUND_DENOM)


def int_nth_root_floor(n: int, deg: int) -> int:
    """Exact floor(n^(1/deg)) using pure integer binary search."""
    require(n >= 0 and deg >= 1, "Invalid root parameters")
    if n in (0, 1) or deg == 1:
        return n
    lo = 1
    hi = 1
    while (hi ** deg) <= n:
        lo = hi
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** deg) <= n:
            lo = mid
        else:
            hi = mid
    return lo


def rpow_nat_interval_series(m: int, a_lo: Fraction, a_hi: Fraction) -> tuple[Fraction, Fraction]:
    """Outward-rounded exact rational bracket for m^[a_lo, a_hi] via exp(alpha * ln(m))."""
    require(m >= 1 and a_lo <= a_hi, "Invalid rpow_nat_interval_series inputs")
    if m == 1:
        return Fraction(1, 1), Fraction(1, 1)
    if a_lo == 0 and a_hi == 0:
        return Fraction(1, 1), Fraction(1, 1)
    if a_lo == a_hi and a_lo.denominator == 1:
        p = a_lo.numerator
        if p >= 0:
            val = Fraction(m ** p, 1)
            return val, val
        val = Fraction(1, m ** (-p))
        return val, val
    ln_lo, ln_hi = ln_pos_rat_interval(Fraction(m, 1))
    prods = [a_lo * ln_lo, a_lo * ln_hi, a_hi * ln_lo, a_hi * ln_hi]
    return exp_interval_real(min(prods), max(prods), terms=16)


def rpow_nat_rat_bisect(m: int, alpha: Fraction, scale_pow10: int = 5) -> tuple[Fraction, Fraction]:
    """Independent integer q-th root bisection bracket for m^(p/q) when denominator q <= 10."""
    require(m >= 1 and alpha.denominator <= 10, "rpow_nat_rat_bisect requires m >= 1 and q <= 10")
    if m == 1 or alpha == 0:
        return Fraction(1, 1), Fraction(1, 1)
    p = alpha.numerator
    q = alpha.denominator
    if q == 1:
        if p >= 0:
            return Fraction(m ** p, 1), Fraction(m ** p, 1)
        return Fraction(1, m ** (-p)), Fraction(1, m ** (-p))
    scale = 10 ** scale_pow10
    abs_p = -p if p < 0 else p
    target = (m ** abs_p) * (scale ** q)
    root_lo = int_nth_root_floor(target, q)
    require((root_lo ** q) <= target < ((root_lo + 1) ** q), "Integer q-th root bracket failed")
    pos_lo = Fraction(root_lo, scale)
    pos_hi = Fraction(root_lo + 1, scale)
    if p > 0:
        return pos_lo, pos_hi
    return Fraction(1, 1) / pos_hi, Fraction(1, 1) / pos_lo


def build_alpha_intervals() -> list[tuple[str, Fraction, Fraction]]:
    """Builds 31 exact rational and irrational-enclosing exponent brackets."""
    exact_rationals = [
        Fraction(-10, 1),
        Fraction(-3, 1),
        Fraction(-2, 1),
        Fraction(-1, 1),
        Fraction(-1, 2),
        Fraction(-1, 3),
        Fraction(-1, 10),
        Fraction(0, 1),
        Fraction(1, 10),
        Fraction(1, 5),
        Fraction(1, 4),
        Fraction(1, 3),
        Fraction(2, 5),
        Fraction(1, 2),
        Fraction(3, 5),
        Fraction(2, 3),
        Fraction(3, 4),
        Fraction(4, 5),
        Fraction(9, 10),
        Fraction(19, 20),
        Fraction(1, 1),
        Fraction(11, 10),
        Fraction(6, 5),
        Fraction(5, 4),
        Fraction(4, 3),
        Fraction(7, 5),
        Fraction(29, 20),
        Fraction(3, 2),
        Fraction(2, 1),
    ]
    cases: list[tuple[str, Fraction, Fraction]] = [
        (f"rat:{a.numerator}/{a.denominator}", a, a) for a in exact_rationals
    ]

    # Irrational 1: alpha = 1 / sqrt(2)
    scale = 10 ** 9
    sq2_floor = int_nth_root_floor(2 * (scale ** 2), 2)
    sq2_lo = Fraction(sq2_floor, scale)
    sq2_hi = Fraction(sq2_floor + 1, scale)
    cases.append(("irr:1/sqrt(2)", rat_floor(Fraction(1, 1) / sq2_hi), rat_ceil(Fraction(1, 1) / sq2_lo)))

    # Irrational 2: Hall's critical threshold beta = 1 / ln(2)
    cases.append(("irr:1/ln(2)", rat_floor(Fraction(1, 1) / LN2_HI), rat_ceil(Fraction(1, 1) / LN2_LO)))
    return cases


def run_negative_controls() -> tuple[int, int]:
    """Executes 8 corrupted negative controls; every one must be detected and rejected."""
    total_nc = 8
    rejected_nc = 0

    # NC1: Omitted hm : 0 < m (at m = 0, D(0, alpha) = empty => delta = 0, while in Lean (0^alpha + 1)/0 = 0).
    delta_m0 = delta_periodic_sieve([])
    lean_rhs_div_zero = Fraction(0, 1)
    if not (delta_m0 < lean_rhs_div_zero):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC1 failed: m=0 decoy unexpectedly satisfied strict inequality")

    # NC2: Corrupted numerator sign (m^alpha - 1) / m instead of (m^alpha + 1) / m at m = 2, alpha = 0.
    m_nc2 = 2
    r_lo_nc2, _ = rpow_nat_interval_series(m_nc2, Fraction(0, 1), Fraction(0, 1))
    _, e_hi_nc2 = exp_interval_real(r_lo_nc2, r_lo_nc2)
    divs_nc2 = [k * m_nc2 + 1 for k in range(1, 10) if Fraction(k * m_nc2 + 1, 1) < e_hi_nc2]
    delta_nc2 = delta_periodic_sieve(divs_nc2)
    corrupted_rhs_nc2 = (r_lo_nc2 - 1) / m_nc2
    if not (delta_nc2 < corrupted_rhs_nc2):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC2 failed: (m^alpha - 1)/m decoy passed at m=2, alpha=0")

    # NC3: Tightened bound m^alpha / (2*m) fails at m = 1, alpha = 1 (delta = 1/2 vs RHS = 1/2).
    delta_m1 = delta_periodic_sieve([2])
    corrupted_rhs_nc3 = Fraction(1, 2 * 1)
    if not (delta_m1 < corrupted_rhs_nc3):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC3 failed: m^alpha / (2*m) decoy passed at m=1")

    # NC4: Omitted congruence condition d == 1 [MOD m] (keeping 1 < d < exp(m^alpha)) at m = 5, alpha = 0.
    require(Fraction(2, 1) < E_UNIT_LO and E_UNIT_HI < Fraction(3, 1), "e bracket check")
    delta_unfiltered_nc4 = delta_periodic_sieve([2])
    rhs_m5_a0 = Fraction(1 + 1, 5)
    if not (delta_unfiltered_nc4 < rhs_m5_a0):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC4 failed: dropping d == 1 [MOD m] unexpectedly passed at m=5, alpha=0")

    # NC5: Relaxed lower endpoint 0 < d instead of 1 < d in Set.Ioo 1 (exp(m^alpha)) at m = 3, alpha = 0.
    delta_with_one_nc5 = delta_periodic_sieve([1])
    rhs_m3_a0 = Fraction(1 + 1, 3)
    if not (delta_with_one_nc5 < rhs_m3_a0):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC5 failed: allowing d=1 unexpectedly passed at m=3, alpha=0")

    # NC6: Mis-scaled cutoff exp(m^(alpha + 1)) instead of exp(m^alpha) at m = 20, alpha = 0.
    # Here (20^0 + 1)/20 = 1/10, while exp(20^1) > 10^8 contains the 8-divisor subset
    # {21, 41, 61, 81, 101, 121, 141, 161} whose exact density > 1/10 (and delta(D_full) >= delta(subset)).
    e20_lo, _ = exp_interval_real(Fraction(20, 1), Fraction(20, 1))
    divs_nc6_sub = [k * 20 + 1 for k in range(1, 9)]
    require(Fraction(divs_nc6_sub[-1], 1) < e20_lo, "NC6 subset bound check")
    delta_nc6_lb = delta_inclusion_exclusion(divs_nc6_sub)
    rhs_m20_a0 = Fraction(1 + 1, 20)
    if not (delta_nc6_lb < rhs_m20_a0):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC6 failed: exp(m^(alpha+1)) decoy unexpectedly passed at m=20, alpha=0")

    # NC7: Corrupted inclusion-exclusion sign (+1 instead of alternating) vs periodic sieve at m = 2, K = 2.
    divs_nc7 = prog_divisors(2, 2)  # [3, 5]
    if delta_periodic_sieve(divs_nc7) != delta_corrupted_unsigned_sum(divs_nc7):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC7 failed: unsigned sum matched exact periodic density on [3, 5]")

    # NC8: False pairwise-coprimality assumption (prod vs lcm in IE) at m = 2, K = 4 (D = [3, 5, 7, 9], gcd(3,9)=3).
    divs_nc8 = prog_divisors(2, 4)
    if delta_periodic_sieve(divs_nc8) != delta_corrupted_product_ie(divs_nc8):
        rejected_nc += 1
    else:
        raise VerificationFailure("NC8 failed: product-IE matched LCM-IE on non-coprime set [3, 5, 7, 9]")

    require(rejected_nc == total_nc, f"Expected {total_nc} rejected negative controls, got {rejected_nc}")
    return rejected_nc, total_nc


def main() -> int:
    checks = 0

    # Gate 1: Exact agreement between Route A (periodic residue sieve) and Route B (pruned LCM IE)
    # wherever L = lcm(D_K(m)) <= 80,000, plus strictness of < 1 and strict union gap for K >= 2.
    sieve_ie_pairs = 0
    for m in range(1, 31):
        for k_max in range(0, 9):
            divs = prog_divisors(m, k_max)
            period = list_lcm(divs)
            if period > 80000:
                continue
            d_sieve = delta_periodic_sieve(divs, lcm_cap=80000)
            d_ie = delta_inclusion_exclusion(divs)
            h_sum = harmonic_prog_sum(m, k_max)

            require(d_sieve == d_ie, f"Sieve vs IE mismatch at m={m}, K={k_max}: {d_sieve} != {d_ie}")
            checks += 1
            require(Fraction(0, 1) <= d_sieve < Fraction(1, 1), f"Density out of [0, 1) at m={m}, K={k_max}")
            checks += 1
            if k_max <= 1:
                require(d_sieve == h_sum, f"Expected exact equality for K<=1 at m={m}, K={k_max}")
            else:
                require(d_sieve < h_sum, f"Expected strict subadditivity for K>=2 at m={m}, K={k_max}")
            checks += 1
            sieve_ie_pairs += 1

    # Gate 2: Algebraic and rational-exponential telescoping verification across 1 <= m <= 80, 0 <= K <= 35.
    telescoping_pairs = 0
    for m in range(1, 81):
        running_h = Fraction(0, 1)
        for k_max in range(0, 36):
            if k_max >= 1:
                d_k = k_max * m + 1
                prev_d = (k_max - 1) * m + 1
                next_d = (k_max + 1) * m + 1
                s_k = Fraction(m, d_k)
                running_h += Fraction(1, d_k)

                require(Fraction(1, 1) - s_k == Fraction(prev_d, d_k), "Step subtraction identity failed")
                checks += 1
                require(prev_d * next_d + m * m == d_k * d_k, "Square gap identity failed")
                checks += 1
                _, exp_step_hi = exp_interval_real(s_k, s_k, terms=12)
                require(exp_step_hi < Fraction(d_k, prev_d), f"Step exp bound failed at m={m}, k={k_max}")
                checks += 1

            _, exp_cum_hi = exp_interval_real(m * running_h, m * running_h, terms=14)
            if k_max == 0:
                require(exp_cum_hi == Fraction(1, 1), "exp(0) exact check failed")
            else:
                require(exp_cum_hi < Fraction(k_max * m + 1, 1), f"Cumulative exp bound failed at m={m}, K={k_max}")
            checks += 1
            telescoping_pairs += 1

    # Gate 3: Extended pruned Inclusion-Exclusion check on larger divisor sets (1 <= m <= 25, 0 <= K <= 11).
    extended_ie_pairs = 0
    for m in range(1, 26):
        for k_max in range(0, 12):
            divs = prog_divisors(m, k_max)
            d_ie = delta_inclusion_exclusion(divs)
            h_sum = harmonic_prog_sum(m, k_max)
            require(Fraction(0, 1) <= d_ie < Fraction(1, 1), f"Extended IE range failure at m={m}, K={k_max}")
            checks += 1
            require(d_ie <= h_sum, f"Extended IE union bound failure at m={m}, K={k_max}")
            checks += 1
            extended_ie_pairs += 1

    # Gate 4: Certified rational-interval sweep over m in [1..50] x 31 exponent brackets (rational + irrational),
    # cross-checking exp(alpha * ln(m)) intervals against integer q-th root bisection whenever q <= 10.
    alpha_cases = build_alpha_intervals()
    grid_pairs = 0
    m1_verified = 0
    nonpos_alpha_verified = 0
    super_beta_verified = 0
    beta_hi = Fraction(1, 1) / LN2_LO

    for m in range(1, 51):
        for label, a_lo, a_hi in alpha_cases:
            require(a_lo <= a_hi, f"Invalid alpha bracket {label}")
            r_lo, r_hi = rpow_nat_interval_series(m, a_lo, a_hi)
            require(r_lo > 0 and r_lo <= r_hi, f"Invalid m^alpha bracket at m={m}, {label}")
            checks += 1

            # Cross-check against independent integer root bisection when exact rational with q <= 10.
            if a_lo == a_hi and a_lo.denominator <= 10:
                b_lo, b_hi = rpow_nat_rat_bisect(m, a_lo, scale_pow10=5)
                require(max(r_lo, b_lo) <= min(r_hi, b_hi), f"Series vs root-bisect mismatch at m={m}, {label}")
                checks += 1

            rhs_lo = (r_lo + 1) / m

            if m == 1:
                require(Fraction(2, 1) < E_UNIT_LO and E_UNIT_HI < Fraction(3, 1), "e in (2, 3) check")
                delta_exact = delta_periodic_sieve([2])
                require(delta_exact == Fraction(1, 2) and rhs_lo == Fraction(2, 1), "m=1 exact value check failed")
                require(delta_exact < r_lo / m < rhs_lo, "m=1 strict inequality check failed")
                checks += 3
                m1_verified += 1
            elif r_hi <= Fraction(10, 1):
                e_lo, e_hi = exp_interval_real(r_lo, r_hi, terms=16)
                require(Fraction(1, 1) < e_lo <= e_hi, f"Invalid exp(m^alpha) bracket at m={m}, {label}")
                checks += 1

                k_lo = (e_lo.numerator - e_lo.denominator) // (e_lo.denominator * m)
                k_hi = (e_hi.numerator - e_hi.denominator) // (e_hi.denominator * m)
                if Fraction(k_lo * m + 1, 1) == e_lo and k_lo > 0:
                    k_lo -= 1
                require(0 <= k_lo <= k_hi, f"Invalid K bracket at m={m}, {label}")
                if a_lo == a_hi:
                    require(k_lo == k_hi, f"Ambiguous divisor boundary at exact rational m={m}, {label}")
                checks += 1

                if k_hi <= 10:
                    divs_hi = prog_divisors(m, k_hi)
                    delta_ub = delta_inclusion_exclusion(divs_hi)
                    h_hi = harmonic_prog_sum(m, k_hi)
                    require(delta_ub <= h_hi, f"IE > harmonic at m={m}, {label}")
                    require(delta_ub < rhs_lo, f"Main inequality delta < (m^alpha + 1)/m failed at m={m}, {label}")
                    checks += 2
                    if k_lo == k_hi:
                        require(h_hi <= r_lo / m < rhs_lo, f"Stronger m^alpha/m bound failed at m={m}, {label}")
                        checks += 1
                else:
                    h_ub = harmonic_prog_certified_upper(m, k_hi)
                    require(min(Fraction(1, 1), h_ub) < rhs_lo, f"Medium-K bound failed at m={m}, {label}")
                    checks += 1

                if a_hi <= 0:
                    require(k_hi == 0, f"Expected empty divisor set for m>=2, alpha<=0 at m={m}, {label}")
                    checks += 1
            else:
                if r_lo >= Fraction(m, 1):
                    require(Fraction(1, 1) < rhs_lo, f"Expected RHS > 1 when m^alpha >= m at m={m}, {label}")
                    checks += 1
                else:
                    _, e_hi = exp_interval_real(r_lo, r_hi, terms=16)
                    k_hi = (e_hi.numerator - e_hi.denominator) // (e_hi.denominator * m)
                    h_ub = harmonic_prog_certified_upper(m, k_hi)
                    require(min(Fraction(1, 1), h_ub) < rhs_lo, f"Large-r_hi O(1) bound failed at m={m}, {label}")
                    checks += 1

            if a_hi <= 0:
                nonpos_alpha_verified += 1
            if a_lo > beta_hi:
                super_beta_verified += 1

            grid_pairs += 1

    # Gate 5: Corrupted negative controls (8/8 must be rejected).
    nc_rejected, nc_total = run_negative_controls()
    checks += nc_rejected

    print("ERDOS_697_DELTA_LT_VERIFIER_STATUS=PASS")
    print(f"SIEVE_VS_IE_PAIRS={sieve_ie_pairs}")
    print(f"TELESCOPING_EXP_PAIRS={telescoping_pairs}")
    print(f"EXTENDED_IE_PAIRS={extended_ie_pairs}")
    print(f"CERTIFIED_M_ALPHA_GRID_PAIRS={grid_pairs}")
    print(f"BOUNDARY_M1_CASES={m1_verified}")
    print(f"BOUNDARY_NONPOS_ALPHA_CASES={nonpos_alpha_verified}")
    print(f"SUPER_HALL_BETA_CASES={super_beta_verified}")
    print(f"NEGATIVE_CONTROLS_REJECTED={nc_rejected}/{nc_total}")
    print(f"TOTAL_EXACT_CHECKS={checks}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
