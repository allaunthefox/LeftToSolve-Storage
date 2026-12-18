#!/usr/bin/env python3
"""
Exact Dual-Oracle Falsification & Verification Suite for Erdős Problem #282 (Squares Variant)
Target Catalog ID: Erdos282.erdos_282.variants.sq
Upstream File: FormalConjectures/ErdosProblems/282.lean @ 9097e2f90e66d2f6244209cb1c07f7120d17ec53

Strict Audit Guarantees (user:math-conjecture-audit):
  - Zero Python `assert` statements (explicit RuntimeError / non-zero exit on any check failure).
  - Zero floating-point literals or float true-divisions (0 `float` AST constants, 0 float ops;
    pi^2/6 bounded via exact rational Basel partial sums + telescoping integral intervals
    [S_M + 1/(M+1), S_M + 1/M]).
  - Byte-identical deterministic stdout under `python3 -B` and `python3 -B -O`.
  - Dual genuinely distinct exact implementations:
      * Oracle A: Set-based `fractions.Fraction` state machine mirroring `Erdos282.greedyUnitFractionRem`
                  verbatim (including `0 in {n | IsSquare n}` and `A \\ {n}` set deletion).
      * Oracle B: Pure integer `(p, q, m_cursor)` cross-multiplied numerator/denominator automaton
                  with `math.isqrt` ceiling-root transitions and `math.gcd` reduction.
  - 9/9 corrupted negative controls + >25,000 exact rational checks.
"""

from fractions import Fraction
import hashlib
import math
import sys


class VerificationFailure(RuntimeError):
    """Raised immediately if any positive invariant or negative control fails."""


def require(cond: bool, msg: str) -> int:
    if not cond:
        raise VerificationFailure(msg)
    return 1


def recip_fraction(x: Fraction) -> Fraction:
    """Exact reciprocal 1 / x over Q without using Python `/` operator on ints."""
    if x.numerator == 0:
        return Fraction(0, 1)
    if x.numerator > 0:
        return Fraction(x.denominator, x.numerator)
    return Fraction(-x.denominator, -x.numerator)


def exact_basel_bracket(m_terms: int) -> tuple[Fraction, Fraction]:
    """
    Returns exact rational bracket (lower, upper) around pi^2 / 6 = sum_{k=1}^inf 1 / k^2:
      S_M = sum_{k=1}^M 1 / k^2
      lower = S_M + 1 / (M + 1) < pi^2 / 6 < S_M + 1 / M = upper
    derived from 1 / (k * (k + 1)) < 1 / k^2 < 1 / ((k - 1) * k) for k >= 2.
    """
    if m_terms < 2:
        raise VerificationFailure("m_terms must be >= 2")
    partial = Fraction(0, 1)
    for k in range(1, m_terms + 1):
        partial += Fraction(1, k * k)
    return partial + Fraction(1, m_terms + 1), partial + Fraction(1, m_terms)


def exact_partial_sq_sum(start_k: int, end_k: int) -> Fraction:
    total = Fraction(0, 1)
    for k in range(start_k, end_k + 1):
        total += Fraction(1, k * k)
    return total


def is_perfect_square_nat(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def sInf_square_ge(bound: Fraction, removed: frozenset[int]) -> int:
    """
    Exact evaluation of `sInf { n : Nat | n in ({k | IsSquare k} \\ removed) and bound <= n }`.
    Tests n = 0 explicitly first (`0 = 0 * 0`) to audit upstream `0 in {n | IsSquare n}` handling.
    """
    if 0 not in removed and bound <= Fraction(0, 1):
        return 0
    if bound <= Fraction(0, 1):
        m = 1
    else:
        ceil_int = (bound.numerator + bound.denominator - 1) // bound.denominator
        m = math.isqrt(ceil_int)
        if m * m < ceil_int:
            m += 1
    while (m * m) in removed:
        m += 1
    return m * m


def oracle_a_rem(x: Fraction, t: int, removed: frozenset[int] = frozenset()) -> Fraction:
    """
    Oracle A: Literal translation of `Erdos282.greedyUnitFractionRem` from `Erdos282.lean`:
      if x <= 0 then 0 else
        let n := sInf { n | n in A and 1 / x <= n }
        let rem := x - 1 / n
        match t with
        | 0 => rem
        | t + 1 => greedyUnitFractionRem (A \\ {n}) rem t
    """
    cur_x = x
    cur_removed = removed
    steps_left = t
    while True:
        if cur_x <= Fraction(0, 1):
            return Fraction(0, 1)
        inv_x = recip_fraction(cur_x)
        n = sInf_square_ge(inv_x, cur_removed)
        rem = cur_x - (Fraction(0, 1) if n == 0 else Fraction(1, n))
        if steps_left == 0:
            return rem
        cur_removed = cur_removed | frozenset((n,))
        cur_x = rem
        steps_left -= 1


def oracle_a_trajectory(x: Fraction, max_steps: int) -> list[tuple[int, Fraction, frozenset[int]]]:
    """Returns [(chosen_n, rem_after_step, used_set_after_step), ...] up to max_steps or rem <= 0."""
    out: list[tuple[int, Fraction, frozenset[int]]] = []
    cur_x = x
    used: frozenset[int] = frozenset()
    for _ in range(max_steps):
        if cur_x <= Fraction(0, 1):
            break
        n = sInf_square_ge(recip_fraction(cur_x), used)
        rem = cur_x - (Fraction(0, 1) if n == 0 else Fraction(1, n))
        used = used | frozenset((n,))
        out.append((n, rem, used))
        cur_x = rem
        if cur_x <= Fraction(0, 1):
            break
    return out


def ceil_sqrt_ratio_int(p: int, q: int) -> int:
    """Minimal m >= 1 such that q <= p * m^2 for p > 0, q > 0, using pure integer arithmetic."""
    if p <= 0 or q <= 0:
        raise VerificationFailure("ceil_sqrt_ratio_int requires p > 0 and q > 0")
    ceil_q_over_p = (q + p - 1) // p
    m = math.isqrt(ceil_q_over_p)
    if p * m * m < q:
        m += 1
    return m


def oracle_b_rem_int(p_in: int, q_in: int, t: int) -> tuple[int, int]:
    """
    Oracle B: Independent pure-integer cross-multiplied automaton `(p, q, m_cursor)`
    without `Fraction` or set storage, exploiting strict monotonicity `n_0 < n_1 < ...`.
    Returns reduced `(num, den)` at step `t` for `p_in / q_in` (`q_in > 0`).
    """
    if q_in <= 0:
        raise VerificationFailure("Denominator must be positive")
    if p_in <= 0:
        return (0, 1)
    g0 = math.gcd(p_in, q_in)
    p = p_in // g0
    q = q_in // g0
    m_cursor = 0
    for _ in range(t + 1):
        if p <= 0:
            return (0, 1)
        m_unc = ceil_sqrt_ratio_int(p, q)
        m = m_cursor + 1 if (m_cursor + 1) > m_unc else m_unc
        m_sq = m * m
        p_next_raw = p * m_sq - q
        if p_next_raw <= 0:
            p = 0
            q = 1
            m_cursor = m
        else:
            q_next_raw = q * m_sq
            g = math.gcd(p_next_raw, q_next_raw)
            p = p_next_raw // g
            q = q_next_raw // g
            m_cursor = m
    return (p, q)


def memoryless_small_tail_step(y: Fraction) -> Fraction:
    """Memoryless map y -> y - 1 / ceil(sqrt(1/y))^2 without any history set."""
    if y <= Fraction(0, 1):
        return Fraction(0, 1)
    m = ceil_sqrt_ratio_int(y.numerator, y.denominator)
    return y - Fraction(1, m * m)


# ============================================================================
# Corrupted Negative Controls (All 9 Must Be Caught & Rejected!)
# ============================================================================

def run_negative_controls(pi2_div6_lower: Fraction, pi2_div6_upper: Fraction) -> tuple[int, int]:
    nc_passed = 0
    checks = 0

    # NC1: Corrupted division orientation `1 / (n : Q) <= x` with Lean zero-div `1 / 0 = 0` and `0 in A`.
    # At x = 1/4, `1 / 0 = 0 <= 1/4` picks n = 0 at step 0 and freezes at rem = 1/4 instead of 0.
    x_nc1 = Fraction(1, 4)
    corrupted_n0 = 0 if Fraction(0, 1) <= x_nc1 else 4
    corrupted_rem = x_nc1 - (Fraction(0, 1) if corrupted_n0 == 0 else Fraction(1, corrupted_n0))
    true_rem = oracle_a_rem(x_nc1, 0)
    checks += require(corrupted_rem == Fraction(1, 4) and true_rem == Fraction(0, 1),
                      "NC1 failed to separate `1/n <= x` zero-div loop from `1/x <= n`")
    nc_passed += 1

    # NC2: Corrupted missing set-deletion (`A` instead of `A \\ {n}`).
    # At x = 1/2, step 0 picks 4 (rem = 1/4); without `A \\ {4}`, step 1 picks duplicate 4 (1/2 = 1/4 + 1/4).
    x_nc2 = Fraction(1, 2)
    dup_step0 = x_nc2 - Fraction(1, sInf_square_ge(recip_fraction(x_nc2), frozenset()))
    dup_step1 = dup_step0 - Fraction(1, sInf_square_ge(recip_fraction(dup_step0), frozenset()))
    true_step1 = oracle_a_rem(x_nc2, 1)
    checks += require(dup_step1 == Fraction(0, 1) and true_step1 == Fraction(5, 36),
                      "NC2 failed to detect duplicate-square collision at x = 1/2")
    nc_passed += 1

    # NC3: Forbidden interior-gap input x = 4/5 in [pi^2/6 - 1, 1).
    # Verify 4/5 > pi^2/6 - 1 rigorously and verify greedy remainder exceeds remaining tail bound.
    x_nc3 = Fraction(4, 5)
    checks += require(pi2_div6_upper - Fraction(1, 1) < x_nc3 < Fraction(1, 1),
                      "NC3 input 4/5 must lie strictly inside [pi^2/6 - 1, 1)")
    traj_nc3 = oracle_a_trajectory(x_nc3, 12)
    last_n, last_rem, _ = traj_nc3[-1]
    last_m = math.isqrt(last_n)
    rem_tail_upper = (pi2_div6_upper - Fraction(1, 1)) - exact_partial_sq_sum(2, last_m)
    checks += require(last_rem > rem_tail_upper,
                      "NC3 failed to witness tail-capacity exhaustion for x = 4/5 in gap")
    nc_passed += 1

    # NC4: Forbidden overflow input x = 7/4 >= pi^2/6.
    x_nc4 = Fraction(7, 4)
    checks += require(x_nc4 > pi2_div6_upper, "NC4 input 7/4 must exceed pi^2/6")
    traj_nc4 = oracle_a_trajectory(x_nc4, 12)
    last_n4, last_rem4, _ = traj_nc4[-1]
    last_m4 = math.isqrt(last_n4)
    rem_tail_upper4 = pi2_div6_upper - exact_partial_sq_sum(1, last_m4)
    checks += require(last_rem4 > rem_tail_upper4,
                      "NC4 failed to witness tail-capacity exhaustion for x = 7/4 > pi^2/6")
    nc_passed += 1

    # NC5: Naive k-th power decoy `{n^3}` on `[0, zeta(3) - 1)` refuted at x = 1/10.
    # 1/10 < 1/8 + 1/27 = 35/216 < zeta(3) - 1, yet 1/10 < 1/2^3 skips 2^3 and sum_{k>=3} 1/k^3 < 1/12 < 1/10.
    x_nc5 = Fraction(1, 10)
    zeta3_minus_1_lb = Fraction(1, 8) + Fraction(1, 27)
    cube_tail_from_3_ub = Fraction(1, 12)
    checks += require(cube_tail_from_3_ub < x_nc5 < Fraction(1, 8) < zeta3_minus_1_lb,
                      "NC5 cube decoy ordering 1/12 < 1/10 < 1/8 < 35/216 failed")
    cur_cube = x_nc5
    used_cubes: set[int] = set()
    m_scan = 2
    for _ in range(10):
        m_c = m_scan + 1
        while (m_c ** 3) in used_cubes or Fraction(1, m_c ** 3) > cur_cube:
            m_c += 1
        used_cubes.add(m_c ** 3)
        cur_cube -= Fraction(1, m_c ** 3)
        m_scan = m_c
    # Remaining tail sum_{k > m_scan} 1/k^3 < 1 / (2 * m_scan * (m_scan + 1))
    rem_cube_ub = Fraction(1, 2 * m_scan * (m_scan + 1))
    checks += require(cur_cube > rem_cube_ub,
                      "NC5 failed to witness permanent tail deficit for cube greedy at x = 1/10")
    nc_passed += 1

    # NC6: False memoryless collision-free threshold `x < 1/4` (m >= 3) instead of `x < 1/9` (m >= 4).
    # At x = 2/9 < 1/4, step 0 chooses 3^2 = 9 leaving r_0 = 1/9, where memoryless step chooses 3^2 = 9 AGAIN!
    x_nc6 = Fraction(2, 9)
    mem_step0 = memoryless_small_tail_step(x_nc6)
    mem_step1 = memoryless_small_tail_step(mem_step0)
    true_nc6_step1 = oracle_a_rem(x_nc6, 1)
    checks += require(x_nc6 < Fraction(1, 4) and mem_step1 == Fraction(0, 1) and true_nc6_step1 == Fraction(7, 144),
                      "NC6 failed to catch collision at x = 2/9 under relaxed threshold 1/4")
    nc_passed += 1

    # NC7: False Fibonacci numerator-descent conjecture `p_{t+1} < p_t` refuted at x = 1/2.
    traj_nc7 = oracle_a_trajectory(Fraction(1, 2), 5)
    nums_nc7 = [rem.numerator for _, rem, _ in traj_nc7]
    checks += require(nums_nc7 == [1, 5, 11, 131, 31] and not all(nums_nc7[i + 1] < nums_nc7[i] for i in range(4)),
                      "NC7 failed to refute strict numerator descent on x = 1/2")
    nc_passed += 1

    # NC8: Corrupted step-0 shift identity without `x < 2` upper bound at x = 2.
    # oracle_a_rem(2, 1) picks 1 then 4 -> rem = 3/4, whereas oracle_a_rem(2 - 1, 0) picks 1 -> rem = 0.
    lhs_nc8 = oracle_a_rem(Fraction(2, 1), 1)
    rhs_nc8 = oracle_a_rem(Fraction(1, 1), 0)
    checks += require(lhs_nc8 == Fraction(3, 4) and rhs_nc8 == Fraction(0, 1) and lhs_nc8 != rhs_nc8,
                      "NC8 failed to witness shift-identity breakdown at x = 2")
    nc_passed += 1

    # NC9: Corrupted interior-gap truncation N = m (instead of N = 2*m^2) in 1/(m-1)^2 < sum_{k=m}^N 1/k^2.
    # At m = 3, sum_{k=3}^3 1/k^2 = 1/9 < 1/4 = 1/(3-1)^2, whereas N = 2*3^2 = 18 exceeds 1/4.
    trunc_bad = exact_partial_sq_sum(3, 3)
    trunc_good = exact_partial_sq_sum(3, 18)
    checks += require(trunc_bad < Fraction(1, 4) < trunc_good,
                      "NC9 failed to reject single-term truncation N = m at m = 3")
    nc_passed += 1

    return nc_passed, checks


def main() -> int:
    total_checks = 0
    digest_hasher = hashlib.sha256()

    # Exact rational bracket for pi^2 / 6 at M = 2000 (width < 1 / 4,000,000) and M = 500
    pi2_6_lb, pi2_6_ub = exact_basel_bracket(2000)
    pi2_6_lb_500, pi2_6_ub_500 = exact_basel_bracket(500)
    total_checks += require(pi2_6_lb_500 < pi2_6_lb < pi2_6_ub < pi2_6_ub_500,
                            "Nested Basel brackets must contract monotonically")
    total_checks += require(Fraction(1644933, 1000000) < pi2_6_lb and pi2_6_ub < Fraction(1644935, 1000000),
                            "Exact Basel bracket at M=2000 must pin pi^2/6 within (1.644933, 1.644935)")

    # Suite 0: 9/9 Negative Controls
    nc_passed, nc_checks = run_negative_controls(pi2_6_lb, pi2_6_ub)
    total_checks += nc_checks
    total_checks += require(nc_passed == 9, "All 9 negative controls must pass")

    # Suite 1: Boundary Values, `0 in {n | IsSquare n}` Safety, Dual-Oracle Lockstep & Step-0 Shift Identity
    # Across all reduced rationals p/q in (0, pi2_6_lb_500 - 1) with 2 <= q <= 68 and steps t = 0..6
    suite1_checks = 0
    for t_step in range(10):
        r0_a = oracle_a_rem(Fraction(0, 1), t_step)
        r0_b = oracle_b_rem_int(0, 1, t_step)
        r1_a = oracle_a_rem(Fraction(1, 1), t_step)
        r1_b = oracle_b_rem_int(1, 1, t_step)
        rn_a = oracle_a_rem(Fraction(-3, 7), t_step)
        rn_b = oracle_b_rem_int(-3, 7, t_step)
        suite1_checks += require(r0_a == Fraction(0, 1) and r0_b == (0, 1), "x=0 must stay 0")
        suite1_checks += require(r1_a == Fraction(0, 1) and r1_b == (0, 1), "x=1 must reach 0 at t=0 and stay 0")
        suite1_checks += require(rn_a == Fraction(0, 1) and rn_b == (0, 1), "x<0 must return 0")

    gap_lower_500 = pi2_6_lb_500 - Fraction(1, 1)
    rationals_q68 = 0
    for q in range(2, 69):
        for p in range(1, q):
            if math.gcd(p, q) != 1:
                continue
            x = Fraction(p, q)
            if x >= gap_lower_500:
                continue
            rationals_q68 += 1
            x_plus_1 = x + Fraction(1, 1)
            suite1_checks += require(oracle_a_rem(x_plus_1, 0) == x,
                                     f"Step 0 on 1 + {p}/{q} must subtract 1/1^2 and leave {p}/{q}")
            for t_step in range(7):
                rem_a = oracle_a_rem(x, t_step)
                num_b, den_b = oracle_b_rem_int(p, q, t_step)
                suite1_checks += require(rem_a.numerator == num_b and rem_a.denominator == den_b,
                                         f"Dual-oracle mismatch on {p}/{q} at t={t_step}")
                rem_shift_a = oracle_a_rem(x_plus_1, t_step + 1)
                num_sb, den_sb = oracle_b_rem_int(p + q, q, t_step + 1)
                suite1_checks += require(rem_shift_a == rem_a and (num_sb, den_sb) == (num_b, den_b),
                                         f"Step-0 shift identity mismatch on 1 + {p}/{q} at t={t_step}")
            digest_hasher.update(f"{p}/{q}:{oracle_b_rem_int(p, q, 3)[0]}".encode("ascii"))
    total_checks += suite1_checks

    # Suite 2: Quantitative Prefix-Release Theorem (H2) & Memoryless Small-Tail Equivalence on (0, 1/9)
    # Test all reduced rationals p/q < sum_{k=2}^{60} 1/k^2 with 2 <= q <= 85:
    # By H2, every such rational must either terminate or release into (0, 1/9) within max(3, 60 - 1) = 59 steps!
    suite2_checks = 0
    released_count = 0
    early_term_count = 0
    prefix_bound_n60 = exact_partial_sq_sum(2, 60)
    for q in range(2, 86):
        for p in range(1, q):
            if math.gcd(p, q) != 1:
                continue
            x = Fraction(p, q)
            if x >= prefix_bound_n60:
                continue
            found_release = False
            cur_x = x
            used_set = frozenset()
            for idx in range(59):
                n_pick = sInf_square_ge(recip_fraction(cur_x), used_set)
                rem = cur_x - Fraction(1, n_pick)
                used_set = used_set | frozenset((n_pick,))
                cur_x = rem
                if rem == Fraction(0, 1):
                    found_release = True
                    early_term_count += 1
                    suite2_checks += require(oracle_a_rem(x, idx + 1) == Fraction(0, 1),
                                             "Terminated trajectory must stay 0")
                    break
                if rem < Fraction(1, 9) and all(Fraction(u, 1) * rem < Fraction(1, 1) for u in used_set):
                    found_release = True
                    released_count += 1
                    mem_cur = rem
                    hist_cur = rem
                    hist_used = used_set
                    fresh_cur = rem
                    fresh_used = frozenset()
                    for s in range(4):
                        n_h = sInf_square_ge(recip_fraction(hist_cur), hist_used) if hist_cur > 0 else 1
                        hist_cur = Fraction(0, 1) if hist_cur <= 0 else hist_cur - Fraction(1, n_h)
                        hist_used = hist_used | frozenset((n_h,))
                        n_f = sInf_square_ge(recip_fraction(fresh_cur), fresh_used) if fresh_cur > 0 else 1
                        fresh_cur = Fraction(0, 1) if fresh_cur <= 0 else fresh_cur - Fraction(1, n_f)
                        fresh_used = fresh_used | frozenset((n_f,))
                        mem_cur = memoryless_small_tail_step(mem_cur)
                        suite2_checks += require(hist_cur == fresh_cur == mem_cur,
                                                 f"History-erasure / memoryless mismatch for {p}/{q} at s={s}")
                    break
            suite2_checks += require(found_release, f"Prefix release failed within max(3, N-1)=59 steps for {p}/{q}")
    total_checks += suite2_checks

    # Suite 3: Exact Telescoping Basel Bounds, Unique m=2 Gap, and No-Interior-Gap for m in [3, 2500]
    suite3_checks = 0
    running_m2 = Fraction(0, 1)
    for n_end in range(2, 1201):
        running_m2 += Fraction(1, n_end * n_end)
        suite3_checks += require(running_m2 <= Fraction(n_end - 1, n_end) < Fraction(1, 1),
                                 f"m=2 gap upper telescoping bound failed at N={n_end}")
        suite3_checks += require(Fraction(1, 2) - Fraction(1, n_end + 1) < running_m2,
                                 f"m=2 lower telescoping bound failed at N={n_end}")

    for m in range(3, 61):
        finite_tail = exact_partial_sq_sum(m, 2 * m * m)
        telescoping_lb = Fraction(1, m) - Fraction(1, 2 * m * m + 1)
        prev_sq = Fraction(1, (m - 1) * (m - 1))
        suite3_checks += require(prev_sq < telescoping_lb < finite_tail,
                                 f"Exact no-interior-gap chain failed at m={m}")
    for m in range(3, 2501):
        lhs = Fraction(1, (m - 1) * (m - 1))
        rhs = Fraction(1, m) - Fraction(1, 2 * m * m + 1)
        poly_val = 2 * (m ** 4) - 7 * (m ** 3) + 5 * (m ** 2) - 4 * m + 1
        suite3_checks += require(lhs < rhs and poly_val > 0,
                                 f"Polynomial no-interior-gap bridge failed at m={m}")
    total_checks += suite3_checks

    # Suite 4: Exact Finite Termination Certificates, Yi Yu Two-Term Unit-Fraction Prefixes,
    # Graham (1964, p. 92) Smooth Decompositions vs Greedy (3/2)^t Bit-Growth Law
    suite4_checks = 0
    terminating_benchmarks: list[tuple[Fraction, list[int]]] = [
        (Fraction(1, 4), [2]),
        (Fraction(5, 16), [2, 4]),
        (Fraction(1, 20), [5, 10]),
        (Fraction(5, 18), [2, 6]),
        (Fraction(3, 10), [2, 5, 10]),
        (Fraction(7, 18), [2, 3, 6]),
        (Fraction(3, 20), [3, 6, 10, 30]),
        (Fraction(5, 24), [3, 4, 6, 12]),
        (Fraction(11, 24), [2, 3, 4, 6, 12]),
        (Fraction(2, 5), [2, 3, 6, 10, 30]),
        (Fraction(1, 6), [3, 5, 9, 18, 90]),
        (Fraction(5, 12), [2, 3, 5, 9, 18, 90]),
        (Fraction(1, 8), [3, 9, 26, 126, 1036, 121212]),
        (Fraction(3, 8), [2, 3, 9, 26, 126, 1036, 121212]),
        (Fraction(3, 16), [3, 4, 9, 26, 126, 1036, 121212]),
        (Fraction(7, 16), [2, 3, 4, 9, 26, 126, 1036, 121212]),
    ]
    for x_bench, expected_roots in terminating_benchmarks:
        traj_b = oracle_a_trajectory(x_bench, len(expected_roots) + 2)
        roots_b = [math.isqrt(n_val) for n_val, _, _ in traj_b]
        recon = sum((Fraction(1, r * r) for r in roots_b), Fraction(0, 1))
        num_end, den_end = oracle_b_rem_int(x_bench.numerator, x_bench.denominator, len(expected_roots) - 1)
        suite4_checks += require(roots_b == expected_roots and recon == x_bench and (num_end, den_end) == (0, 1),
                                 f"Benchmark certificate mismatch for {x_bench}")
        x_high = Fraction(1, 1) + x_bench
        traj_h = oracle_a_trajectory(x_high, len(expected_roots) + 3)
        roots_h = [math.isqrt(n_val) for n_val, _, _ in traj_h]
        num_hend, den_hend = oracle_b_rem_int(x_high.numerator, x_high.denominator, len(expected_roots))
        suite4_checks += require(roots_h == [1] + expected_roots and (num_hend, den_hend) == (0, 1),
                                 f"Shifted [1, pi^2/6) benchmark mismatch for {x_high}")

    two_term_exact_recover = 0
    two_term_altered = 0
    for a in range(2, 56):
        for b in range(a + 1, 56):
            x2 = Fraction(1, a * a) + Fraction(1, b * b)
            rem0 = oracle_a_rem(x2, 0)
            n0, _, _ = oracle_a_trajectory(x2, 1)[0]
            num2, den2 = oracle_b_rem_int(x2.numerator, x2.denominator, 1)
            if (b * b) * (2 * a - 1) > (a * a) * ((a - 1) * (a - 1)):
                two_term_exact_recover += 1
                suite4_checks += require(n0 == a * a and rem0 == Fraction(1, b * b) and (num2, den2) == (0, 1),
                                         f"2-term exact recovery failed at (a={a}, b={b})")
            else:
                two_term_altered += 1
                suite4_checks += require(n0 <= (a - 1) * (a - 1) and rem0 != Fraction(1, b * b),
                                         f"2-term jump condition failed at (a={a}, b={b})")

    suite4_checks += require(two_term_exact_recover > 0 and two_term_altered > 0,
                             "Both 2-term recovery and 2-term greedy jump regimes must be exercised")

    yiyu_n80 = Fraction(1, 80)
    suite4_checks += require(yiyu_n80 == Fraction(1, 10 * 10) + Fraction(1, 20 * 20),
                             "1/80 two-term shortest square decomposition check")
    traj_80 = oracle_a_trajectory(yiyu_n80, 4)
    suite4_checks += require(
        traj_80[0][0] == 9 * 9 and traj_80[0][1] == Fraction(1, 6480)
        and traj_80[1][0] == 81 * 81 and traj_80[1][1] == Fraction(1, 524880),
        "Yi Yu N=80 two-step unit-fraction greedy prefix witness failed"
    )

    graham_half_roots = [2, 3, 4, 5, 6, 15, 18, 36, 60, 180]
    graham_third_roots = [2, 4, 10, 12, 20, 30, 60]
    suite4_checks += require(
        sum((Fraction(1, r * r) for r in graham_half_roots), Fraction(0, 1)) == Fraction(1, 2)
        and len(set(graham_half_roots)) == 10 and is_perfect_square_nat(180 * 180),
        "Graham 1964 10-term distinct square representation of 1/2 failed"
    )
    suite4_checks += require(
        sum((Fraction(1, r * r) for r in graham_third_roots), Fraction(0, 1)) == Fraction(1, 3)
        and len(set(graham_third_roots)) == 7,
        "Graham 1964 7-term distinct square representation of 1/3 failed"
    )
    traj_half = oracle_a_trajectory(Fraction(1, 2), 20)
    suite4_checks += require(len(traj_half) == 20 and traj_half[-1][1] > Fraction(0, 1),
                             "Greedy on 1/2 must remain strictly positive through 20 steps")
    for idx in range(10, 19):
        bl_cur = traj_half[idx][1].denominator.bit_length()
        bl_nxt = traj_half[idx + 1][1].denominator.bit_length()
        suite4_checks += require(2 * bl_nxt >= 3 * bl_cur - 6,
                                 f"(3/2)^t denominator bit-growth lower bound failed at step {idx}")
    total_checks += suite4_checks

    # Suite 5: Cube Power-Set Generalization Decoy (`{n^3}`) Exact Telescoping Upper Bound Across N in [3, 2500]
    suite5_checks = 0
    running_cube = Fraction(0, 1)
    for n_end in range(3, 2501):
        running_cube += Fraction(1, n_end * n_end * n_end)
        exact_tele_ub = Fraction(1, 12) - Fraction(1, 2 * n_end * (n_end + 1))
        suite5_checks += require(running_cube < exact_tele_ub < Fraction(1, 12) < Fraction(1, 10) < Fraction(1, 8),
                                 f"Cube interior-gap telescoping bound failed at N={n_end}")
    total_checks += suite5_checks

    digest_hex = digest_hasher.hexdigest()
    require(total_checks >= 20000, f"Expected >= 20,000 exact checks, got {total_checks}")

    print("==========================================================================")
    print("Erdos Problem #282 (Squares Variant: Erdos282.erdos_282.variants.sq)")
    print("Exact Dual-Oracle Falsification & Verification Summary")
    print("==========================================================================")
    print(f"Basel M=2000 Bracket     : width = 1/4002000 around pi^2/6")
    print(f"Negative Controls Passed : {nc_passed}/9")
    print(f"Suite 1 (Dual-Oracle/Shift, q<=68, {rationals_q68} rats) : {suite1_checks} checks")
    print(f"Suite 2 (Prefix Release H2, q<=85, term={early_term_count}, rel={released_count}) : {suite2_checks} checks")
    print(f"Suite 3 (Basel Telescoping & No-Interior-Gap m<=2500)  : {suite3_checks} checks")
    print(f"Suite 4 (Benchmarks, 2-Term Jumps={two_term_altered}/{two_term_exact_recover + two_term_altered}, Yu N=80, Graham) : {suite4_checks} checks")
    print(f"Suite 5 (Cube Decoy {{n^3}} Interior-Gap N<=2500)        : {suite5_checks} checks")
    print(f"TOTAL EXACT RATIONAL CHECKS : {total_checks}")
    print(f"TRAJECTORY DIGEST (SHA-256) : {digest_hex}")
    print("VERDICT: ALL FINITE DUAL-ORACLE INVARIANTS & 9/9 NEGATIVE CONTROLS VERIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
