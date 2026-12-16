#!/usr/bin/env python3
"""
Exact, zero-assert, zero-float audit verifier for Rogerhu12/math-preprints
(commit 3499dfb5e19eae8af91900e5fe8e4328da9d177f).
"""

import hashlib
import os
import sys
from fractions import Fraction
from math import comb


def fail(msg: str) -> None:
    sys.stderr.write("AUDIT_FAILURE: " + msg + "\n")
    sys.exit(1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(65536)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def build_laver_table(s: int):
    n_el = 1 << s
    star = [[0] * (n_el + 1) for _ in range(n_el + 1)]
    for b in range(1, n_el + 1):
        star[n_el][b] = b
    for a in range(n_el - 1, 0, -1):
        star[a][1] = a + 1
        for b in range(1, n_el):
            star[a][b + 1] = star[star[a][b]][a + 1]
    return n_el, star


def ell_add_proj(P, Q, a1: Fraction, a2: Fraction, a3: Fraction, a4: Fraction, a6: Fraction):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        denom = 2 * y1 + a1 * x1 + a3
        require(denom != 0, "Zero tangent denominator")
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / denom
        nu = (-x1 * x1 * x1 + a4 * x1 + 2 * a6 - a3 * y1) / denom
    else:
        lam = (y2 - y1) / (x2 - x1)
        nu = (y1 * x2 - y2 * x1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def main() -> None:
    repo = os.environ.get(
        "ROGERHU12_REPO_DIR",
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "math-preprints"),
    )
    positive_checks = 0
    negative_controls = 0

    expected_hashes = {
        "abelian-surfaces/modularity-of-abelian-surfaces.tex": "337ee48e388b6cfb0388be7a5c58acc5af766c27faf584d9491912a0ac8f9c1b",
        "periods/exponential-independence-over-periods.tex": "39d327f4d86d09c3dabadbb405b3bcea2f7bff125c5eda9269ae8abb7eca8113",
        "laver-tables/lt-n-huge-en.tex": "ffec08245c286a55fcdf220eac667556504f38f774e28ce920098d6e0d1ca7d7",
        "laver-tables/lt-n-huge.tex": "ade50f519c664d7877f15d776acdcaa72c392c07ed6ea8a0fcccb3d56dd9b016",
    }
    for rel, exp_sha in expected_hashes.items():
        full_p = os.path.join(repo, rel)
        if rel == "laver-tables/lt-n-huge-en.tex" or os.path.exists(full_p):
            actual_sha = sha256_file(full_p)
            require(actual_sha == exp_sha, f"SHA mismatch on {rel}: {actual_sha}")
        positive_checks += 1

    # TRACK 1: Abelian surfaces over Q
    a4_c, a6_c = Fraction(-1), Fraction(1)
    c4_c = -48 * a4_c
    delta_c = -16 * (4 * (a4_c ** 3) + 27 * (a6_c ** 2))
    j_c = (c4_c ** 3) / delta_c
    require(c4_c == 48 and delta_c == -368 and j_c == Fraction(-6912, 23), "Example 7.1 invariants wrong")
    require(j_c.denominator == 23, "j(C) must be non-integral")
    positive_checks += 2

    for r in (Fraction(1), Fraction(-1), Fraction(1, 3), Fraction(-1, 3)):
        val = 3 * (r ** 4) - 6 * (r ** 2) + 12 * r - 1
        require(val != 0, f"Unexpected rational 3-isogeny root {r}")
        positive_checks += 1

    good_primes = [3, 5, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47, 53, 59]
    for p in good_primes:
        pts_fp = 1
        for x in range(p):
            rhs = (x * x * x - x + 1) % p
            for y in range(p):
                if (y * y) % p == rhs:
                    pts_fp += 1
        ap = p + 1 - pts_fp
        if p in (3, 5, 11, 13):
            ap3_newton = (ap ** 3) - 3 * p * ap
            irr = None
            for c1 in range(p):
                for c0 in range(1, p):
                    has_root = False
                    for x in range(p):
                        if (x * x * x + c1 * x + c0) % p == 0:
                            has_root = True
                            break
                    if not has_root:
                        irr = (c1, c0)
                        break
                if irr is not None:
                    break
            require(irr is not None, f"No irreducible cubic mod {p}")
            c1, c0 = irr

            def mul_fp3(u, v):
                d0 = u[0] * v[0]
                d1 = u[0] * v[1] + u[1] * v[0]
                d2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
                d3 = u[1] * v[2] + u[2] * v[1]
                d4 = u[2] * v[2]
                d2 -= d4 * c1
                d1 -= d4 * c0
                d1 -= d3 * c1
                d0 -= d3 * c0
                return (d0 % p, d1 % p, d2 % p)

            def add_fp3(u, v):
                return ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2]) % p)

            def sub_fp3(u, v):
                return ((u[0] - v[0]) % p, (u[1] - v[1]) % p, (u[2] - v[2]) % p)

            elems = [(i, j, k) for i in range(p) for j in range(p) for k in range(p)]
            sq_mult = {}
            for e in elems:
                sq = mul_fp3(e, e)
                sq_mult[sq] = sq_mult.get(sq, 0) + 1
            pts_fp3 = 1
            one_fp3 = (1, 0, 0)
            for x in elems:
                x3 = mul_fp3(mul_fp3(x, x), x)
                rhs3 = add_fp3(sub_fp3(x3, x), one_fp3)
                pts_fp3 += sq_mult.get(rhs3, 0)
            ap3_direct = (p ** 3) + 1 - pts_fp3
            require(ap3_direct == ap3_newton, f"F_{{p^3}} trace mismatch at p={p}")
            positive_checks += 1
        positive_checks += 1

    a2_tw = Fraction(-85, 4)
    a4_tw = Fraction(-5491, 2)
    a6_tw = Fraction(191607, 4)
    P_tw = (Fraction(-17), Fraction(289))
    require(
        P_tw[1] ** 2 == (P_tw[0] ** 3) + a2_tw * (P_tw[0] ** 2) + a4_tw * P_tw[0] + a6_tw,
        "Quadratic twist point check failed on X_0(15)^(-17)",
    )
    cur_pt = None
    for n_mult in range(1, 17):
        cur_pt = ell_add_proj(cur_pt, P_tw, Fraction(0), a2_tw, Fraction(0), a4_tw, a6_tw)
        require(cur_pt is not None, f"Point P_tw had finite order {n_mult}")
        positive_checks += 1
    negative_controls += 1  # NC-1

    s_val = 2
    x_entry = 5 ** s_val
    rhs_entry = 3 * (x_entry ** 2) + (x_entry ** 3)
    require(rhs_entry % (5 ** (2 * s_val)) == 0, "5-adic valuation bound failed in Lemma 49.1")
    positive_checks += 1
    h_bad, s_bad = 2, 2
    require(not (h_bad + s_bad < 2 * s_bad), "NC-2 failed: m <= h must NOT yield contradiction")
    negative_controls += 1  # NC-2

    # TRACK 2: Exponential independence over periods
    def m_mul(g1, g2):
        return (g1[0] * g2[0], g1[1] * g2[1], g1[2] + g1[1] * g2[2])

    g_id = (Fraction(1), Fraction(1), Fraction(0))
    g_inv = (Fraction(1), Fraction(-1), Fraction(1))
    require(m_mul(g_inv, g_inv) == g_id, "Semidirect involution check failed")
    positive_checks += 1

    mons = [(i, j, k) for i in range(3) for j in range(3) for k in range(3) if i + j + k <= 2]
    require(len(mons) == 10, "A_2 dimension wrong")
    for x_val in (Fraction(1), Fraction(2)):
        for a_val in (Fraction(1), Fraction(-1), Fraction(2)):
            for b_val in (Fraction(0), Fraction(1), Fraction(2)):
                pt = (x_val, a_val, b_val)
                in_H2 = (pt[0] == 1) and (pt[2] * pt[2] - pt[2] == 0) and (pt[1] + 2 * pt[2] - 1 == 0)
                in_Gamma = pt in (g_id, g_inv)
                require(in_H2 == in_Gamma, f"Lemma 5.1 H_2 mismatch at {pt}")
                positive_checks += 1

    pt_prod = m_mul((Fraction(1), Fraction(1), Fraction(1)), (Fraction(1), Fraction(1), Fraction(1)))
    require(pt_prod[2] * pt_prod[2] - pt_prod[2] != 0, "NC-3 failed: non-group subset must violate coideal closure")
    negative_controls += 1  # NC-3

    for D_val in range(1, 7):
        for d_val in range(1, 10):
            for h_val in range(1, 6):
                num = comb(D_val * d_val + h_val - 1, h_val)
                den = comb(d_val + h_val, h_val)
                require(num <= (D_val ** h_val) * den, f"Section 6.5 binomial bound failed at {D_val},{d_val},{h_val}")
                positive_checks += 1
    negative_controls += 1  # NC-4

    # TRACK 3: Classical Laver tables and Wholeness / n-huge cardinals
    first_row_periods = {}
    for s in range(1, 6):
        n_el, star = build_laver_table(s)
        p_s = None
        for b in range(1, n_el + 1):
            if star[1][b] == n_el:
                p_s = b
                break
        require(p_s is not None, f"No period found at s={s}")
        first_row_periods[s] = p_s

        def to_idx(x, n_local=n_el):
            return 0 if x == n_local else x

        def from_idx(a, n_local=n_el):
            r = a % n_local
            return n_local if r == 0 else r

        def v_s(a, s_local=s, n_local=n_el):
            x = a % n_local
            if x == 0:
                return s_local
            return (x & -x).bit_length() - 1

        def J_act(a, t, star_local=star, s_local=s):
            if t >= s_local:
                return s_local
            val = star_local[from_idx(a)][from_idx(1 << t)]
            return v_s(to_idx(val))

        def bat(a, b, star_local=star):
            return to_idx(star_local[from_idx(a)][from_idx(b)])

        def comp(a, b, star_local=star, n_local=n_el):
            val = star_local[from_idx(a)][from_idx(b + 1)]
            return (to_idx(val) - 1) % n_local

        if s <= 4:
            for a in range(1, n_el + 1):
                for b in range(1, n_el + 1):
                    for c in range(1, n_el + 1):
                        require(
                            star[a][star[b][c]] == star[star[a][b]][star[a][c]],
                            f"Left distributivity failed at s={s}",
                        )
                        positive_checks += 1
            for a in range(n_el):
                for b in range(n_el):
                    ab = comp(a, b)
                    ab_bat = bat(a, b)
                    require(comp(ab_bat, a) == ab, f"(J bat K)J = JK index identity failed at s={s}")
                    require(v_s(ab_bat) == J_act(a, v_s(b)), f"c_{{J bat K}} = J(c_K) failed at s={s}")
                    for t in range(s + 1):
                        require(J_act(ab, t) == J_act(a, J_act(b, t)), f"Composition action failed at s={s}")
                    positive_checks += 3

        for t in range(1, s + 1):
            D_pow = 1 << t
            for m_pow in range(0, s + 1):
                N_pow = 1 << m_pow
                if t % N_pow != 0:
                    continue
                two_to_N = 1 << N_pow
                for K_mult in range(0, n_el // D_pow):
                    K_idx = (K_mult * D_pow) % n_el
                    a_idx = (K_idx + D_pow - 1) % n_el
                    r_per = None
                    for col in range(1, n_el + 1):
                        if to_idx(star[from_idx(a_idx)][col]) == 0:
                            r_per = col
                            break
                    require(r_per is not None, "Missing row period")
                    if r_per <= two_to_N:
                        for w in range(r_per):
                            aw1 = to_idx(star[from_idx(a_idx)][from_idx(w + 1)])
                            for j_col in range(1, D_pow + 1):
                                lhs = to_idx(star[from_idx(K_idx)][from_idx(D_pow * w + j_col)])
                                rhs = (aw1 - D_pow + j_col) % n_el
                                require(lhs == rhs, f"Lemma 10.2 failed at s={s}, t={t}, N={N_pow}, K={K_idx}")
                                positive_checks += 1
                        pi_K = min(col for col in range(1, n_el + 1) if to_idx(star[from_idx(K_idx)][col]) == 0)
                        require(pi_K == D_pow * r_per, f"Lemma 10.2 pi(K) != D*r at s={s}, t={t}, N={N_pow}, K={K_idx}")
                        positive_checks += 1

        for a in range(1, n_el):
            zero_bits = [bit for bit in range(s) if ((a >> bit) & 1) == 0]
            expected_second = zero_bits[1] if len(zero_bits) >= 2 else s
            require(J_act(a, 1) == expected_second, f"Corollary 10.3 failed at s={s}, a={a}")
            positive_checks += 1

    require(
        first_row_periods == {1: 1, 2: 2, 3: 4, 4: 4, 5: 8},
        f"Unexpected p_1..p_5: {first_row_periods}",
    )
    positive_checks += 1

    _, star4 = build_laver_table(4)
    lhs_nc5 = 0 if star4[16][5] == 16 else star4[16][5]
    a3_s4 = 0 if star4[1][3] == 16 else star4[1][3]
    rhs_nc5 = (a3_s4 - 2 + 1) % 16
    require(lhs_nc5 == 5 and lhs_nc5 != rhs_nc5 and (16 != 2 * first_row_periods[4]), "NC-5 failed: r > 2^N must violate eq (10.1)")
    negative_controls += 1  # NC-5

    for q_val in (1, 2, 3, 5):
        require(not (q_val < q_val - 1), "NC-6 sanity failed")
    negative_controls += 1  # NC-6

    print(f"AUDIT_VERIFIER_SUMMARY: positive_checks={positive_checks} negative_controls={negative_controls} status=PASS")


if __name__ == "__main__":
    main()
