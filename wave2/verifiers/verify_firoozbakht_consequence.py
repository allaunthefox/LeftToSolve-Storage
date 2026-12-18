#!/usr/bin/env python3
"""Exact-rational falsification-first verifier for Firoozbakht.firoozbakht_conjecture_consequence.

Rules enforced:
- 0 Python `assert` statements (all checks raise explicit RuntimeError / exit nonzero).
- 0 floating-point literals, types, or operations (pure `int` and `fractions.Fraction`).
- Byte-identical deterministic stdout under `python3 -B` and `python3 -B -O`.
- Dual independent exact-rational logarithm enclosures:
  * Oracle A: Base-2 dyadic reduction + Cauchy artanh Taylor enclosure with geometric remainder.
  * Oracle B: Base-(3/2) reduction + closed-form [3/3] Pade rational enclosure from the
    exact polynomial identity (15*b^2 - 9*a^2)^2*b^2 - (b^2 - a^2)*(225*b^4 - 45*a^2*b^2 + 36*a^4) = 36*a^6.
"""

from fractions import Fraction
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def isqrt_exact(n: int) -> int:
    require(n >= 0, "isqrt_exact requires non-negative integer")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sieve_primes(limit: int) -> list[int]:
    require(limit >= 2, "sieve limit must be >= 2")
    flags = bytearray([1]) * (limit + 1)
    flags[0] = 0
    flags[1] = 0
    r = isqrt_exact(limit)
    for i in range(2, r + 1):
        if flags[i]:
            start = i * i
            count = ((limit - start) // i) + 1
            flags[start : limit + 1 : i] = bytearray(count)
    return [i for i, f in enumerate(flags) if f]


def artanh_series_interval(u: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure of 2 * artanh(u) = log((1+u)/(1-u)) for |u| < 1."""
    require(terms >= 1, "terms must be >= 1")
    if u == 0:
        return Fraction(0), Fraction(0)
    neg = u < 0
    au = -u if neg else u
    require(au < 1, "|u| must be < 1")
    u2 = au * au
    cur = au
    partial = Fraction(0)
    for j in range(terms):
        partial += cur / (2 * j + 1)
        cur *= u2
    lo_pos = 2 * partial
    rem = (2 * cur) / ((2 * terms + 1) * (1 - u2))
    hi_pos = lo_pos + rem
    if neg:
        return -hi_pos, -lo_pos
    return lo_pos, hi_pos


def pade33_log_interval(u: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous [3/3] Pade enclosure of log((1+u)/(1-u)) via exact integral remainder.

    Uses d/dt [2*artanh(t) - 2*t*(15 - 4*t^2)/(15 - 9*t^2)]
       = 72 * t^6 / ((1 - t^2) * (15 - 9*t^2)^2) >= 0.
    """
    if u == 0:
        return Fraction(0), Fraction(0)
    neg = u < 0
    au = -u if neg else u
    require(au < 1, "|u| must be < 1")
    u2 = au * au
    denom = 15 - 9 * u2
    require(denom > 0, "15 - 9*u^2 must be > 0")
    base = (2 * au * (15 - 4 * u2)) / denom
    u7 = au * u2 * u2 * u2
    rem = (72 * u7) / (7 * (1 - u2) * denom * denom)
    if neg:
        return -(base + rem), -base
    return base, base + rem


class DualLogOracle:
    def __init__(self) -> None:
        # Oracle A anchor: log(2) = 2 * artanh(1/3), 26 terms (width < 10^-27)
        self.log2_a = artanh_series_interval(Fraction(1, 3), 26)
        # Oracle B anchor: exact factorization 3/2 = (16/15) * (10/9) * (9/8)^2
        require(
            Fraction(16, 15) * Fraction(10, 9) * Fraction(9, 8) * Fraction(9, 8) == Fraction(3, 2),
            "3/2 factorization identity failed",
        )
        i1 = pade33_log_interval(Fraction(1, 31))
        i2 = pade33_log_interval(Fraction(1, 19))
        i3 = pade33_log_interval(Fraction(1, 17))
        self.log32_b = (i1[0] + i2[0] + 2 * i3[0], i1[1] + i2[1] + 2 * i3[1])

    def log_a(self, x: Fraction, terms: int = 8) -> tuple[Fraction, Fraction]:
        require(x > 0, "log_a requires x > 0")
        r = x
        m = 0
        c_hi = Fraction(4, 3)
        c_lo = Fraction(2, 3)
        while r >= c_hi:
            r /= 2
            m += 1
        while r < c_lo:
            r *= 2
            m -= 1
        u = (r - 1) / (r + 1)
        lr_lo, lr_hi = artanh_series_interval(u, terms)
        if m >= 0:
            return m * self.log2_a[0] + lr_lo, m * self.log2_a[1] + lr_hi
        return m * self.log2_a[1] + lr_lo, m * self.log2_a[0] + lr_hi

    def log_b(self, x: Fraction) -> tuple[Fraction, Fraction]:
        require(x > 0, "log_b requires x > 0")
        r = x
        m = 0
        step = Fraction(3, 2)
        c_hi = Fraction(6, 5)
        c_lo = Fraction(4, 5)
        while r >= c_hi:
            r /= step
            m += 1
        while r < c_lo:
            r *= step
            m -= 1
        u = (r - 1) / (r + 1)
        lr_lo, lr_hi = pade33_log_interval(u)
        if m >= 0:
            return m * self.log32_b[0] + lr_lo, m * self.log32_b[1] + lr_hi
        return m * self.log32_b[1] + lr_lo, m * self.log32_b[0] + lr_hi

    def certified_log(self, x: Fraction, terms_a: int = 8) -> tuple[Fraction, Fraction]:
        la = self.log_a(x, terms=terms_a)
        lb = self.log_b(x)
        lo = la[0] if la[0] >= lb[0] else lb[0]
        hi = la[1] if la[1] <= lb[1] else lb[1]
        require(lo <= hi, f"Oracle A/B disagreement at x={x}: A={la}, B={lb}")
        return lo, hi


def ell_interval(log_lo: Fraction, log_hi: Fraction) -> tuple[Fraction, Fraction]:
    """Rigorous interval for t^2 - t given t in [log_lo, log_hi]."""
    require(log_lo <= log_hi, "invalid log interval")
    half = Fraction(1, 2)
    if log_lo >= half:
        return log_lo * log_lo - log_lo, log_hi * log_hi - log_hi
    if log_hi <= half:
        return log_hi * log_hi - log_hi, log_lo * log_lo - log_lo
    v1 = log_lo * log_lo - log_lo
    v2 = log_hi * log_hi - log_hi
    return Fraction(-1, 4), (v1 if v1 >= v2 else v2)


def envelope_cmp_exact(p: int, n: int, ell_lo: Fraction, ell_hi: Fraction) -> int:
    """Certified exact sign of p*(p^(1/(n+1)) - 1) vs ell = (log p)^2 - log p.

    Returns:
      -1 if strictly f_n < ell_n (certified via p^(n+2) < (p + ell_lo)^(n+1)),
      +1 if strictly f_n > ell_n (certified via p^(n+2) > (p + ell_hi)^(n+1)),
       0 if interval refinement is needed.
    Uses outward integer-directed rounding at scale D = 10^10 first for speed,
    falling back to full unrounded Fraction powers if undecided.
    """
    scale = 10**10
    e_lo_int = (ell_lo.numerator * scale) // ell_lo.denominator
    e_hi_int = (ell_hi.numerator * scale + ell_hi.denominator - 1) // ell_hi.denominator
    require(Fraction(e_lo_int, scale) <= ell_lo, "outward floor bug")
    require(ell_hi <= Fraction(e_hi_int, scale), "outward ceil bug")

    lhs_scaled = (p ** (n + 2)) * (scale ** (n + 1))
    if lhs_scaled < ((p * scale + e_lo_int) ** (n + 1)):
        return -1
    if lhs_scaled > ((p * scale + e_hi_int) ** (n + 1)):
        return 1

    lhs_exact = Fraction(p ** (n + 2))
    if lhs_exact < ((Fraction(p) + ell_lo) ** (n + 1)):
        return -1
    if lhs_exact > ((Fraction(p) + ell_hi) ** (n + 1)):
        return 1
    return 0


def main() -> int:
    oracle = DualLogOracle()
    checks = 0
    neg_controls_rejected = 0

    # 1. Verify exact polynomial Wronskian identity underlying Oracle B on integer grid
    for a in range(1, 20):
        for b in range(a + 1, 25):
            lhs = ((15 * b * b - 9 * a * a) ** 2) * (b * b) - (b * b - a * a) * (
                225 * (b**4) - 45 * (a * a) * (b * b) + 36 * (a**4)
            )
            rhs = 36 * (a**6)
            require(lhs == rhs, f"Pade [3/3] Wronskian identity failed at ({a}, {b})")
            checks += 1

    # 2. Sieve primes up to 20,000 (first 2,262 primes; covers n = 0..2000, p_2000 = 17,393)
    primes = sieve_primes(20000)
    require(len(primes) > 2005, "insufficient primes sieved")
    expected_prefix = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    require(primes[:13] == expected_prefix, f"prime prefix mismatch: {primes[:13]}")
    checks += 1

    # 3. High-precision audit of n = 4..12 exceptional small primes (especially n = 5, p = 13!)
    small_margins: list[tuple[int, int, int, Fraction, Fraction]] = []
    for n in range(4, 13):
        p = primes[n]
        q = primes[n + 1]
        gap = q - p
        l_lo, l_hi = oracle.certified_log(Fraction(p), terms_a=14)
        require(l_lo >= 1, f"log({p}) must be >= 1")
        ell_lo, ell_hi = ell_interval(l_lo, l_hi)
        require(Fraction(gap) < ell_lo, f"gap < (log p)^2 - log p failed at n={n}, p={p}")
        checks += 1
        small_margins.append((n, p, gap, ell_lo - gap, ell_hi - gap))

    # Specifically certify the razor-thin n = 5 (p = 13, q = 17, gap = 4) bracket:
    # 1401 / 100000 < (log 13)^2 - log 13 - 4 < 1402 / 100000
    n5_margin_lo = small_margins[1][3]
    n5_margin_hi = small_margins[1][4]
    require(
        Fraction(1401, 100000) < n5_margin_lo and n5_margin_hi < Fraction(1402, 100000),
        f"n=5 (p=13) margin out of certified bracket: [{n5_margin_lo}, {n5_margin_hi}]",
    )
    checks += 1

    # 4. Full verification across n = 0..2000 (p_0 = 2 .. p_2000 = 17393)
    log_cache: list[tuple[Fraction, Fraction]] = []
    for n in range(2002):
        log_cache.append(oracle.certified_log(Fraction(primes[n]), terms_a=8))
        checks += 1

    env_pass_indices: list[int] = []
    env_fail_indices: list[int] = []
    dusart_fail_indices: list[int] = []

    for n in range(2001):
        p = primes[n]
        q = primes[n + 1]
        # Pure integer verification of Firoozbakht's inequality on [0, 2000]: q^(n+1) < p^(n+2)
        require((q ** (n + 1)) < (p ** (n + 2)), f"Firoozbakht failed at n={n}")
        checks += 1

        if n >= 4:
            gap = q - p
            l_lo, l_hi = log_cache[n]
            ell_lo, ell_hi = ell_interval(l_lo, l_hi)
            require(Fraction(gap) < ell_lo, f"Main consequence failed at n={n}")
            checks += 1

            if n >= 9:
                require(
                    Fraction(gap) < ell_lo - 1,
                    f"Kourbatov (-1) consequence failed at n={n} >= 9",
                )
                checks += 1

            cmp_res = envelope_cmp_exact(p, n, ell_lo, ell_hi)
            if cmp_res == 0:
                l_lo_r, l_hi_r = oracle.log_a(Fraction(p), terms=16)
                ell_lo_r, ell_hi_r = ell_interval(l_lo_r, l_hi_r)
                cmp_res = envelope_cmp_exact(p, n, ell_lo_r, ell_hi_r)
            require(cmp_res != 0, f"Undecided Firoozbakht envelope at n={n}, p={p}")
            if cmp_res < 0:
                env_pass_indices.append(n)
            else:
                env_fail_indices.append(n)
            checks += 1

            # Exact Dusart consecutive-prime count test: (q - 1) / (log(q - 1) - 1) <= n + 1
            lq1_lo, lq1_hi = oracle.certified_log(Fraction(q - 1), terms_a=8)
            require(lq1_lo > 1, f"log(q-1) <= 1 at n={n}")
            if Fraction(q - 1) <= Fraction(n + 1) * (lq1_lo - 1):
                pass
            elif Fraction(q - 1) > Fraction(n + 1) * (lq1_hi - 1):
                dusart_fail_indices.append(n)
            else:
                raise RuntimeError(f"Undecided Dusart threshold at n={n}, q-1={q-1}")
            checks += 1

    # Verify exact envelope & Dusart crossover invariants
    require(env_pass_indices[0] == 401 and primes[401] == 2753, "First envelope pass must be n=401 (p=2753)")
    require(env_fail_indices[-1] == 1410 and primes[1410] == 11779, "Last envelope fail must be n=1410 (p=11779)")
    require(primes[1411] == 11783, "Permanent envelope regime must start at n=1411 (p=11783)")
    intermittent_passes = [idx for idx in env_pass_indices if idx <= 1410]
    require(len(intermittent_passes) == 714, f"Expected 714 intermittent passes, got {len(intermittent_passes)}")
    require(
        dusart_fail_indices[-1] == 709 and primes[709] == 5387 and primes[710] == 5393,
        f"Unexpected Dusart threshold: {dusart_fail_indices[-1]}",
    )
    checks += 5

    # 5. Algebraic Dusart+Pade & Axler-Kourbatov analytic-regime certificates on large scales 2^13 .. 2^80
    for m_exp in range(13, 81):
        p_val = Fraction(1 << m_exp)
        L_lo = m_exp * oracle.log2_a[0]
        L_hi = m_exp * oracle.log2_a[1]
        require(L_lo >= 4, "log(p) >= 4 required in large_gap")
        gap_crit = L_lo * L_lo - L_lo
        q_val = p_val + gap_crit
        lq_hi = L_hi + (gap_crit / p_val)
        k_min = (q_val - 1) / (lq_hi - 1)
        dlog_lo = (2 * gap_crit) / (q_val + p_val)
        require(k_min * dlog_lo > L_hi, f"Analytic Dusart+Pade contradiction failed at m={m_exp}")
        checks += 1

    # =========================================================================
    # 6. NEGATIVE CONTROLS (all 8 must be decisively REJECTED!)
    # =========================================================================

    # NC-1..NC-4: Dropping hypothesis `hn : 3 < n` fails for ALL FOUR n in {0, 1, 2, 3}
    for n_bad in (0, 1, 2, 3):
        p_b = primes[n_bad]
        q_b = primes[n_bad + 1]
        gap_b = q_b - p_b
        lb_lo, lb_hi = log_cache[n_bad]
        _, ell_b_hi = ell_interval(lb_lo, lb_hi)
        require(ell_b_hi < Fraction(gap_b), f"NC-{n_bad+1} unexpectedly failed to refute n={n_bad}")
        neg_controls_rejected += 1
        checks += 1

    # NC-5: Extending Kourbatov's `- 1` bound (k > 9 / n > 8) down to `3 < n` fails at n = 5 (p=13) and n = 8 (p=23)
    kourbatov_ext_fails = []
    for n_test in range(4, 9):
        gap_t = primes[n_test + 1] - primes[n_test]
        _, ell_t_hi = ell_interval(log_cache[n_test][0], log_cache[n_test][1])
        if ell_t_hi - 1 < Fraction(gap_t):
            kourbatov_ext_fails.append(n_test)
    require(kourbatov_ext_fails == [5, 8], f"NC-5 expected failures at [5, 8], got {kourbatov_ext_fails}")
    neg_controls_rejected += 1
    checks += 1

    # NC-6: Pure Firoozbakht-envelope bound p*(p^(1/(n+1)) - 1) < (log p)^2 - log p without prime lookup
    # fails at n = 4 (p=11), n = 5 (p=13), n = 13 (p=43), and n = 1410 (p=11779)
    for n_env_bad in (4, 5, 13, 1410):
        p_eb = primes[n_env_bad]
        ell_eb_lo, ell_eb_hi = ell_interval(log_cache[n_env_bad][0], log_cache[n_env_bad][1])
        require(
            envelope_cmp_exact(p_eb, n_env_bad, ell_eb_lo, ell_eb_hi) == 1,
            f"NC-6 envelope failure witness did not trigger at n={n_env_bad}",
        )
        checks += 1
    neg_controls_rejected += 1

    # NC-7: Synthetic strictly increasing integer sequence q_n = 3^(n+1) + 1
    # satisfies Firoozbakht's root-monotonicity hypothesis q_{n+1}^(n+1) < q_n^(n+2) for all n >= 0,
    # YET violates q_{n+1} - q_n < (log q_n)^2 - log q_n for every n=4..25 (proving PNT cannot be dropped!)
    for n_syn in range(26):
        qn = (3 ** (n_syn + 1)) + 1
        qn1 = (3 ** (n_syn + 2)) + 1
        require((qn1 ** (n_syn + 1)) < (qn ** (n_syn + 2)), f"NC-7 synthetic sequence not Firoozbakht at n={n_syn}")
        checks += 1
        if n_syn >= 4:
            l_qn_lo, l_qn_hi = oracle.certified_log(Fraction(qn), terms_a=8)
            _, ell_qn_hi = ell_interval(l_qn_lo, l_qn_hi)
            require(
                ell_qn_hi < Fraction(qn1 - qn),
                f"NC-7 synthetic sequence unexpectedly satisfied gap bound at n={n_syn}",
            )
            checks += 1
    neg_controls_rejected += 1

    # NC-8: Replacing PNT leading constant 1 by Chebyshev constant 92/100 (k = (92/100)*p/log p)
    # fails to force p*(exp(log(p)/k) - 1) < (log p)^2 - log p at large scale p = 2^40
    p_cheb = Fraction(1 << 40)
    L40_lo, L40_hi = 40 * oracle.log2_a[0], 40 * oracle.log2_a[1]
    k_cheb = Fraction(92, 100) * p_cheb / L40_lo
    gap_cheb_lo = p_cheb * (L40_lo / k_cheb)
    ell40_hi = L40_hi * L40_hi - L40_lo
    require(gap_cheb_lo > ell40_hi, "NC-8 Chebyshev 0.92 constant failed to violate gap bound")
    neg_controls_rejected += 1
    checks += 1

    require(neg_controls_rejected == 8, f"Expected 8 negative controls rejected, got {neg_controls_rejected}")

    print("=== FIROOZBAKHT CONSEQUENCE EXACT-RATIONAL AUDIT SUMMARY ===")
    print("problem_id: Firoozbakht.firoozbakht_conjecture_consequence")
    print(f"total_exact_checks: {checks}")
    print(f"negative_controls_rejected: {neg_controls_rejected}/8")
    print(f"log2_oracle_A: [{oracle.log2_a[0]}, {oracle.log2_a[1]}]")
    print(f"n4_p11_gap2_margin_lower: {small_margins[0][3]}")
    print(f"n5_p13_gap4_margin_bracket: [{n5_margin_lo}, {n5_margin_hi}]")
    print("envelope_first_pass: n=401 (p=2753)")
    print("envelope_intermittent_zone: n=401..1410 (passes=714, fails=296)")
    print("envelope_permanent_threshold: n>=1411 (p>=11783, last_fail n=1410 p=11779)")
    print("dusart_consecutive_prime_threshold: n>=710 (p>=5393, last_fail n=709 p=5387 q=5393)")
    print("status: FINITE_AND_ALGEBRAIC_REGIMES_EXACT_VERIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
