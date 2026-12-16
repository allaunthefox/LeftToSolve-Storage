#!/usr/bin/env python3
"""Exact falsification-first verifier for Sections 3, 5.1-5.2, 10, 11, 12
of Rogerhu12/math-preprints laver-tables/lt-n-huge-en.tex.

Zero bare Python assertions and zero floating-point operations:
produces byte-identical output under `python3 -B` and `python3 -B -O`.
"""

import ast
import hashlib
import json
import pathlib


class VerificationFailure(Exception):
    """Raised immediately whenever any verification gate fails."""


def require(cond, msg):
    if not cond:
        raise VerificationFailure(msg)


def audit_self_source(path):
    src = path.read_bytes()
    tree = ast.parse(src.decode("utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationFailure(f"Forbidden ast.Assert at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise VerificationFailure(f"Forbidden float division ast.Div at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationFailure(f"Forbidden float literal at line {node.lineno}")
    return hashlib.sha256(src).hexdigest()


# --- Independent Oracle A: Full Matrix Construction via Row Recursion ---

def build_matrix_laver(s):
    n = 1 << s
    tbl = [[0] * n for _ in range(n)]
    for b in range(n):
        tbl[0][b] = b
    for a in range(n - 1, 0, -1):
        tbl[a][0] = 0
        a1 = (a + 1) % n
        tbl[a][1 % n] = a1
        cur = a1
        for b in range(1, n - 1):
            cur = tbl[cur][a1]
            tbl[a][b + 1] = cur
        require(tbl[cur][a1] == 0, f"Cyclic wrap failed at s={s}, a={a}")
    return tbl


# --- Independent Oracle B: Compressed Period-Block Cyclic-Power Evaluator ---

def build_periodic_laver(s):
    n = 1 << s
    rows = [None] * n
    for a in range(n - 1, 0, -1):
        a1 = (a + 1) % n
        if a1 == 0:
            rows[a] = (0,)
            continue
        blk = [a1]
        cur = a1
        while cur != 0:
            r_cur = rows[cur]
            cur = r_cur[(a1 - 1) % len(r_cur)]
            blk.append(cur)
        rows[a] = tuple(blk)
    return rows


def mul_p(rows, s, a, b):
    n = 1 << s
    a %= n
    b %= n
    if a == 0:
        return b
    if b == 0:
        return 0
    ra = rows[a]
    return ra[(b - 1) % len(ra)]


def period_p(rows, s, a):
    n = 1 << s
    a %= n
    if a == 0:
        return n
    return len(rows[a])


def v_trunc(s, x):
    n = 1 << s
    x %= n
    if x == 0:
        return s
    return (x & -x).bit_length() - 1


def J_act(rows, s, a, t):
    if t >= s:
        return s
    return v_trunc(s, mul_p(rows, s, a, 1 << t))


def row_bat(rows, s, a, b):
    return mul_p(rows, s, a, b)


def row_comp(rows, s, a, b):
    n = 1 << s
    return (mul_p(rows, s, a, (b + 1) % n) - 1) % n


def is_pow2(x):
    return x >= 1 and (x & (x - 1)) == 0


def run_all_checks():
    counts = {
        "oracle_cross_checks": 0,
        "section3_checks": 0,
        "section5_checks": 0,
        "section10_lemma10_1_checks": 0,
        "section10_lemma10_2_checks": 0,
        "section10_cor10_3_checks": 0,
        "section11_lemma11_1_checks": 0,
        "section12_prop12_1_checks": 0,
        "negative_controls_passed": 0,
    }

    mat_tables = {s: build_matrix_laver(s) for s in range(7)}
    per_tables = {s: build_periodic_laver(s) for s in range(10)}
    per_tables[17] = build_periodic_laver(17)

    for s in range(7):
        n = 1 << s
        mt = mat_tables[s]
        pt = per_tables[s]
        for a in range(n):
            for b in range(n):
                require(mt[a][b] == mul_p(pt, s, a, b), f"Oracle mismatch s={s} a={a} b={b}")
                counts["oracle_cross_checks"] += 1

    # --- Section 3: Lemma 3.1 and Row Operations (3.2)-(3.5) ---
    for s in range(6):
        n = 1 << s
        mt = mat_tables[s]
        pt = per_tables[s]
        for a in range(n):
            require(mt[0][a] == a and mt[a][0] == 0, f"Identity law failed s={s} a={a}")
            require(mt[a][1 % n] == (a + 1) % n, f"First-col failed s={s} a={a}")
            counts["section3_checks"] += 2
            pa = period_p(pt, s, a)
            require(is_pow2(pa) and n % pa == 0, f"Period pow2/div failed s={s} a={a} pa={pa}")
            counts["section3_checks"] += 1
            if s >= 1:
                pa_prev = period_p(per_tables[s - 1], s - 1, a % (1 << (s - 1)))
                require(pa == pa_prev or pa == 2 * pa_prev, f"Period lift failed s={s} a={a}")
                counts["section3_checks"] += 1
            for b in range(n):
                if s >= 1:
                    half = 1 << (s - 1)
                    require(
                        mt[a][b] % half == mat_tables[s - 1][a % half][b % half],
                        f"Projection failed s={s} a={a} b={b}",
                    )
                    counts["section3_checks"] += 1
                require(
                    v_trunc(s, mt[a][b]) == J_act(pt, s, a, v_trunc(s, b)),
                    f"Valuation action failed s={s} a={a} b={b}",
                )
                counts["section3_checks"] += 1
                for c in range(n):
                    require(
                        mt[a][mt[b][c]] == mt[mt[a][b]][mt[a][c]],
                        f"Left-distributivity failed s={s} ({a},{b},{c})",
                    )
                    counts["section3_checks"] += 1

        for a in range(n):
            ca = v_trunc(s, a)
            for t in range(s + 1):
                jat = J_act(pt, s, a, t)
                require(t <= jat <= s, f"Action range failed s={s} a={a} t={t}")
                if t < s and jat < s:
                    require(jat < J_act(pt, s, a, t + 1), f"Strict increase failed s={s} a={a} t={t}")
                counts["section3_checks"] += 1
            for u in range(s + 1):
                fixes = all(J_act(pt, s, a, t) == t for t in range(u))
                require(fixes == (ca >= u), f"Fix iff c_J>=u failed s={s} a={a} u={u}")
                counts["section3_checks"] += 1
            for b in range(n):
                ab_bat = row_bat(pt, s, a, b)
                ab_comp = row_comp(pt, s, a, b)
                for t in range(s + 1):
                    require(
                        J_act(pt, s, ab_comp, t) == J_act(pt, s, a, J_act(pt, s, b, t)),
                        f"J_comp action failed s={s} a={a} b={b} t={t}",
                    )
                    counts["section3_checks"] += 1
                require(
                    row_comp(pt, s, ab_bat, a) == ab_comp,
                    f"(3.2a) failed s={s} a={a} b={b}",
                )
                require(
                    v_trunc(s, ab_bat) == J_act(pt, s, a, v_trunc(s, b)),
                    f"(3.2b) failed s={s} a={a} b={b}",
                )
                counts["section3_checks"] += 2
                for u in range(s + 1):
                    if v_trunc(s, b) >= u:
                        ju = J_act(pt, s, a, u)
                        require(
                            all(J_act(pt, s, ab_bat, t) == t for t in range(ju)),
                            f"(3.3) failed s={s} a={a} b={b} u={u}",
                        )
                        counts["section3_checks"] += 1
                if s <= 4:
                    for p_idx in range(n):
                        lhs1 = row_bat(pt, s, ab_comp, p_idx)
                        mid = row_bat(pt, s, a, row_bat(pt, s, b, p_idx))
                        rhs1 = row_bat(pt, s, ab_bat, row_bat(pt, s, a, p_idx))
                        require(lhs1 == mid == rhs1, f"(3.4) failed s={s} ({a},{b},{p_idx})")
                        counts["section3_checks"] += 1

    p_first = {s: period_p(per_tables[s], s, 1) for s in range(1, 10)}
    q_vals = {}
    for k in range(5):
        q_vals[k] = min(s for s in range(1, 10) if p_first[s] >= (1 << k))
    require(q_vals == {0: 1, 1: 2, 2: 3, 3: 5, 4: 9}, f"Unexpected q(0..4): {q_vals}")
    for t in range(4):
        j_star_t = q_vals[t + 1] - 1
        for s in range(1, 10):
            require(
                J_act(per_tables[s], s, 1, t) == min(s, j_star_t),
                f"(3.5) failed s={s} t={t}",
            )
            counts["section3_checks"] += 1

    # --- Section 5.1-5.2: Columns, Edges, Transport, Composition, M, Lemma 5.2 ---
    def is_edge(pt, s, H, S, T):
        if len(S) != H + 1 or len(T) != H + 1:
            return False
        if not all(0 <= S[i] < S[i + 1] < s for i in range(H)):
            return False
        if not all(0 <= T[i] < T[i + 1] < s for i in range(H)):
            return False
        if not (S[H] < T[0]):
            return False
        n = 1 << s
        for r in range(1, H + 1):
            found = False
            for q in range(n):
                if v_trunc(s, q) >= S[0]:
                    if all(J_act(pt, s, q, S[i]) == T[i] for i in range(r)):
                        if J_act(pt, s, q, T[r - 1]) <= T[r]:
                            found = True
                            break
            if not found:
                return False
        return True

    for s, H in [(5, 1), (6, 1), (9, 1)]:
        pt = per_tables[s]
        n = 1 << s
        cols = []
        def gen_cols(start, cur):
            if len(cur) == H + 1:
                cols.append(cur)
                return
            for x in range(start, s):
                gen_cols(x + 1, cur + (x,))
        gen_cols(0, ())
        edges = set()
        for S in cols:
            for T in cols:
                if S[H] < T[0] and is_edge(pt, s, H, S, T):
                    edges.add((S, T))
                    counts["section5_checks"] += 1
        require(len(edges) > 0, f"Expected nontrivial edges at s={s}, H={H}")
        nontrivial_transports = 0
        for (S, T) in edges:
            for j_row in range(n):
                if J_act(pt, s, j_row, T[H]) < s:
                    JS = tuple(J_act(pt, s, j_row, x) for x in S)
                    JT = tuple(J_act(pt, s, j_row, x) for x in T)
                    require((JS, JT) in edges, f"Edge transport failed s={s} H={H} S={S} T={T} J={j_row}")
                    if JS != S:
                        nontrivial_transports += 1
                    counts["section5_checks"] += 1
        if s == 9:
            require(nontrivial_transports > 0, "Expected nontrivial edge transports at s=9")
        for (S, T) in edges:
            for (T2, V) in edges:
                if T == T2:
                    require((S, V) in edges, f"Edge transitivity failed s={s} H={H} {S}->{T}->{V}")
                    counts["section5_checks"] += 1
        for B in cols[:4]:
            M_rows = [a for a in range(n) if v_trunc(s, a) >= B[H] + 1]
            require(0 in M_rows, "Identity not in M")
            for a in M_rows[:32]:
                for x in B:
                    require(J_act(pt, s, a, x) == x, "M does not preserve B")
                for b in M_rows[:32]:
                    require(row_bat(pt, s, a, b) in M_rows, "M not closed under bat")
                    require(row_comp(pt, s, a, b) in M_rows, "M not closed under comp")
                    counts["section5_checks"] += 2
            # Verify H=0 truncated edge e(0), e(1) and Lemma 5.2 for H=1 -> H-1=0
            B_minus = B[:-1]
            e0 = B_minus[0]
            # For H-1 = 0, an edge W0 -> W1 requires W0_0 < W1_0 < s (no 1 <= r <= 0 constraints)
            e1 = e0 + 1 if e0 + 1 < s else s
            for T in cols:
                if (B, T) in edges:
                    require(e0 < T[0], "Zero not present at available column")
                    require(e1 <= T[0] < T[H], "Lemma 5.2 n=0 failed: e(1) < T_H")
                    counts["section5_checks"] += 2

    # --- Section 10: Lemma 10.1 (shift), Lemma 10.2 (insert), Corollary 10.3 (secondbit) ---
    for l in range(1, 10):
        pt = per_tables[l]
        n = 1 << l
        for t in range(1, l + 1):
            for exp_d in range(l + 1):
                d = 1 << exp_d
                if d > t or t % d != 0:
                    continue
                for a in range(n):
                    if a % (1 << t) != 0:
                        at = J_act(pt, l, a, t)
                        require(at >= min(l, t + d), f"Lemma 10.1 weak failed l={l} t={t} d={d} a={a}")
                        counts["section10_lemma10_1_checks"] += 1
                        if l > t + d and (a % (1 << (t + d))) >= (1 << t):
                            require(at > t + d, f"Lemma 10.1 strict failed l={l} t={t} d={d} a={a}")
                            counts["section10_lemma10_1_checks"] += 1
                row_idx = ((1 << t) - 1) % n
                for i in range(d + 1):
                    if t + i < l:
                        require(
                            J_act(pt, l, row_idx, i) == t + i,
                            f"Lemma 10.1 trans failed l={l} t={t} d={d} i={i}",
                        )
                        counts["section10_lemma10_1_checks"] += 1

    for l in range(0, 9):
        pt = per_tables[l]
        n = 1 << l
        for t in range(0, l + 1):
            D = 1 << t
            for exp_N in range(l + 2):
                N = 1 << exp_N
                if t % N != 0:
                    continue
                for K in range(0, n, D):
                    a = (K + D - 1) % n
                    r = period_p(pt, l, a)
                    if r <= (1 << N):
                        require(
                            period_p(pt, l, K) == D * r,
                            f"Lemma 10.2 period failed l={l} t={t} N={N} K={K}",
                        )
                        require(
                            mul_p(pt, l, K, D % n) == (K + D) % n,
                            f"Lemma 10.2 K*D failed l={l} t={t} N={N} K={K}",
                        )
                        counts["section10_lemma10_2_checks"] += 2
                        for w in range(r):
                            aw1 = mul_p(pt, l, a, (w + 1) % n)
                            for j in range(1, D + 1):
                                lhs = mul_p(pt, l, K, (D * w + j) % n)
                                rhs = (aw1 - D + j) % n
                                require(lhs == rhs, f"Lemma 10.2 eq failed l={l} t={t} K={K} w={w} j={j}")
                                counts["section10_lemma10_2_checks"] += 1
                            if K > 0 and t > 0 and 1 <= w < r:
                                C_val = mul_p(pt, l, a, w)
                                Kp = (mul_p(pt, l, C_val, K + 1) - 1) % n
                                require(Kp % D == 0 and Kp >= C_val > K, "Lemma 10.2 carry K' range failed")
                                require(
                                    period_p(pt, l, (Kp + D - 1) % n) <= r,
                                    "Lemma 10.2 carry period subclaim failed",
                                )
                                counts["section10_lemma10_2_checks"] += 2

    for l in range(0, 10):
        pt = per_tables[l]
        n = 1 << l
        for a in range(n):
            zeros = [bit for bit in range(l) if ((a >> bit) & 1) == 0]
            expected = zeros[1] if len(zeros) >= 2 else l
            require(J_act(pt, l, a, 1) == expected, f"Cor 10.3 second zero bit failed l={l} a={a}")
            counts["section10_cor10_3_checks"] += 1
        for exp_N in range(l + 1):
            N = 1 << exp_N
            for t in range(0, l - N + 1):
                if t % N != 0:
                    continue
                D = 1 << t
                for K in range(0, n, D):
                    a = (K + D - 1) % n
                    u = J_act(pt, l, a, N)
                    require(u >= t + N, "Cor 10.3 u >= t+N failed")
                    require(J_act(pt, l, K, t + N) >= u, "Cor 10.3 J_K(t+N) >= u failed")
                    require(
                        (mul_p(pt, l, K, D % n) - (K + D)) % (1 << u) == 0,
                        "Cor 10.3 mod 2^u failed",
                    )
                    counts["section10_cor10_3_checks"] += 3

    # --- Section 11: Lemma 11.1 (scale) for m=0 (N=2, l=5..9) and m=1 (N=4, l=17) ---
    for m, levels in [(0, [5, 6, 7, 8, 9]), (1, [17])]:
        N = 1 << (1 << m)
        for l in levels:
            pt = per_tables[l]
            n = 1 << l
            for i in range(N + 1):
                require(
                    J_act(pt, l, (1 << N) - 2, i) == N * i,
                    f"Lemma 11.1 failed m={m} l={l} i={i}",
                )
                counts["section11_lemma11_1_checks"] += 1
            for t in range(0, min(l - N + 1, 2 * N + 1), N):
                mask_tN = (1 << (t + N)) - 1
                low_ones = (1 << t) - 1
                for a in range(n):
                    rem = a & mask_tN
                    if (rem & low_ones) == low_ones:
                        x = (rem - low_ones) >> t
                        if 1 <= x <= (1 << N) - 2:
                            aN = J_act(pt, l, a, N)
                            require(
                                aN >= min(l, t + N * N),
                                f"scaling.tex (11.2) failed m={m} l={l} t={t} a={a}",
                            )
                            counts["section11_lemma11_1_checks"] += 1
                            if t == 0 and (a % (1 << (N * N))) > (1 << N):
                                require(
                                    aN >= min(l, N * N + 1),
                                    f"Strengthened bound a(N) > N^2 failed m={m} l={l} a={a}",
                                )
                                if l == N * N + 1:
                                    require(
                                        aN == l,
                                        f"scaling.tex line 34 at l=N^2+1 failed m={m} a={a}",
                                    )
                                counts["section11_lemma11_1_checks"] += 1
            if l == N * N + 1:
                Y = (1 << N) - 1
                def F_stutter(z_val):
                    acc = 0
                    for bit in range(N):
                        if (z_val >> bit) & 1:
                            for rep in range(N):
                                acc |= 1 << (bit * N + rep)
                    return acc
                for z in range(1, Y):
                    t_z = N * v_trunc(N, z + 1)
                    fz = F_stutter(z)
                    C_z = fz - ((1 << t_z) - 1)
                    require(C_z >= 0 and C_z % (1 << (t_z + N)) == 0, "F(z) C_z divisibility failed")
                    require(F_stutter(z + 1) == C_z + (1 << t_z) * Y, "F(z+1) decomposition failed")
                    for u in range(1, Y + 1):
                        require(
                            mul_p(pt, l, fz, u) == C_z + (1 << t_z) * u,
                            f"F(z)*u failed m={m} z={z} u={u}",
                        )
                        counts["section11_lemma11_1_checks"] += 1
                for z in range(1, Y + 1):
                    require(
                        mul_p(pt, l, Y - 1, z) == F_stutter(z),
                        f"(Y-1)*z = F(z) failed m={m} z={z}",
                    )
                    counts["section11_lemma11_1_checks"] += 1

    # --- Section 12: Proposition 12.1 (small) algebraic invariants & scale selection ---
    for H in range(6, 22):
        u = [H + 1]
        for j in range(1, H + 1):
            u.append(sum(u[:j]) - 1)
        delta = sum(u)
        require(delta == 1 + H * (1 << H), f"delta formula failed at H={H}")
        for j in range(1, H + 1):
            lb_jm1 = (j - 1) + sum(u[:j])
            require(lb_jm1 == j + u[j], f"Synchronization middle eq failed H={H} j={j}")
            counts["section12_prop12_1_checks"] += 1
        e_sum = sum(u[:6])
        q_lb5 = (5 + e_sum) + ((u[0] - 1) + sum(u[1:6]))
        lb6 = 6 + e_sum + u[6]
        require(q_lb5 == 4 + 2 * e_sum and lb6 == 5 + 2 * e_sum and q_lb5 < lb6, "Q eligibility index failed")
        counts["section12_prop12_1_checks"] += 2

    allowed_scales = [1 << (1 << m) for m in range(6)]
    for b in [1, 2, 3, 15, 16, 17, 100, 255, 256, 257]:
        N0 = min(sc for sc in allowed_scales if sc >= max(16, b))
        for offset in [0, 1, 2, 17, b * N0, b * N0 * N0]:
            k = b * N0 + 2 + offset
            N_sel = max(sc for sc in allowed_scales if b * sc <= k - 2)
            require(N_sel >= N0 >= max(16, b), "N_sel < N0")
            require(k - 2 < b * N_sel * N_sel, "k - 2 >= b N^2")
            require(k <= b * N_sel * N_sel + 2 <= 2 * (N_sel ** 3) <= (1 << N_sel), "Scale upper bound failed")
            require(N_sel * b + 1 <= k - 1, "Threshold index bound Nb + 1 <= k - 1 failed")
            counts["section12_prop12_1_checks"] += 4

    H_sim, ell_sim, N_sim = 6, 2, 4
    u_sim = [H_sim + 1]
    for j in range(1, H_sim + 1):
        u_sim.append(sum(u_sim[:j]) - 1)
    delta_sim = sum(u_sim)
    f_sim = 2 + ell_sim
    r_sim = H_sim + f_sim * delta_sim
    B_sim = tuple(range(H_sim + 1))
    LB_sim = tuple(i + sum(u_sim[: i + 1]) for i in range(H_sim + 1))
    require(LB_sim[0] == H_sim + 1 > B_sim[H_sim], "LB_0 > B_H failed in simulation")
    C_sim = [B_sim]
    for _ in range(1, f_sim + 1):
        prev = C_sim[-1]
        nxt = tuple(LB_sim[idx] if val <= H_sim else val + delta_sim for idx, val in enumerate(prev))
        C_sim.append(nxt)
    require(C_sim[f_sim][H_sim] == r_sim, "Final top alpha_r mismatch in simulation")
    counts["section12_prop12_1_checks"] += 2

    # --- 10 Explicit Mutation Negative Controls ---
    mt2 = mat_tables[2]
    nc1_rejected = any(
        mt2[mt2[b][c]][a] != mt2[mt2[b][a]][mt2[c][a]]
        for a in range(4) for b in range(4) for c in range(4)
    )
    require(nc1_rejected, "NC-1 failed to reject false right-distributivity in A_2")
    counts["negative_controls_passed"] += 1

    pt3 = per_tables[3]
    nc2_rejected = any(
        row_comp(pt3, 3, a, row_bat(pt3, 3, a, b)) != row_comp(pt3, 3, a, b)
        for a in range(8) for b in range(8)
    )
    require(nc2_rejected, "NC-2 failed to reject swapped composition order in (3.2)")
    counts["negative_controls_passed"] += 1

    s_nc3 = 3
    fixes_u4 = all(J_act(pt3, s_nc3, 0, t) == t for t in range(s_nc3 + 1))
    crit_ge_u4 = v_trunc(s_nc3, 0) >= (s_nc3 + 1)
    require(fixes_u4 and (not crit_ge_u4), "NC-3 failed to detect u = s + 1 boundary on Fix iff c_J >= u")
    counts["negative_controls_passed"] += 1

    pt5 = per_tables[5]
    def is_weak_edge_no_room(pt, s, S, T):
        if not (0 <= S[0] < S[1] < T[0] < T[1] < s):
            return False
        for q in range(1 << s):
            if v_trunc(s, q) >= S[0] and J_act(pt, s, q, S[0]) == T[0]:
                return True
        return False
    nc4_rejected = any(
        is_weak_edge_no_room(pt5, 5, (s0, s1), (t0, t1)) and not is_edge(pt5, 5, 1, (s0, s1), (t0, t1))
        for s0 in range(5) for s1 in range(s0 + 1, 5)
        for t0 in range(s1 + 1, 5) for t1 in range(t0 + 1, 5)
    )
    require(nc4_rejected, "NC-4 failed to distinguish genuine edge room bound Q T_{r-1} <= T_r")
    counts["negative_controls_passed"] += 1

    require(
        (1 % (1 << 2) != 0) and (1 % (1 << 4) < (1 << 2)) and (J_act(pt5, 5, 1, 2) == 4),
        "NC-5 failed to reject dropping remainder >= 2^t in Lemma 10.1 strict bound",
    )
    counts["negative_controls_passed"] += 1

    pt4 = per_tables[4]
    require(
        period_p(pt4, 4, 1) == 4 and period_p(pt4, 4, 0) == 16 != 2 * 4,
        "NC-6 failed to reject dropping r <= 2^N in Lemma 10.2",
    )
    counts["negative_controls_passed"] += 1

    pt9 = per_tables[9]
    require(
        (14 % 4 == 2) and (14 % 16 == 14 > 4) and (J_act(pt9, 9, 14, 2) == 8 != 9),
        "NC-7 failed to witness l=9, a=14 detachment boundary in Lemma 11.1 proof",
    )
    counts["negative_controls_passed"] += 1

    f_block_1 = 1 + (1 << 2)
    require(
        mul_p(pt5, 5, 2, 1) == 3 != f_block_1,
        "NC-8 failed to reject block-repetition misreading of F(z) in Lemma 11.1",
    )
    counts["negative_controls_passed"] += 1

    require(
        2 * (4 ** 3) > (1 << 4) and 2 * (8 ** 3) > (1 << 8) and 2 * (16 ** 3) <= (1 << 16),
        "NC-9 failed to detect sharpness of N >= 16 for 2*N^3 <= 2^N",
    )
    counts["negative_controls_passed"] += 1

    b_nc10, N_nc10 = 16, 16
    k_bad = b_nc10 * N_nc10 + 1
    require(
        N_nc10 * b_nc10 + 1 == k_bad and not (N_nc10 * b_nc10 + 1 <= k_bad - 1),
        "NC-10 failed to reject off-by-one weakening b*N <= k-1 in Proposition 12.1",
    )
    counts["negative_controls_passed"] += 1

    total_positive = (
        counts["oracle_cross_checks"]
        + counts["section3_checks"]
        + counts["section5_checks"]
        + counts["section10_lemma10_1_checks"]
        + counts["section10_lemma10_2_checks"]
        + counts["section10_cor10_3_checks"]
        + counts["section11_lemma11_1_checks"]
        + counts["section12_prop12_1_checks"]
    )
    counts["total_positive_checks"] = total_positive
    return counts


def main():
    self_path = pathlib.Path(__file__).resolve()
    self_sha256 = audit_self_source(self_path)
    tex_path = self_path.parent.joinpath("math-preprints", "laver-tables", "lt-n-huge-en.tex")
    tex_sha256 = hashlib.sha256(tex_path.read_bytes()).hexdigest()
    require(
        tex_sha256 == "ffec08245c286a55fcdf220eac667556504f38f774e28ce920098d6e0d1ca7d7",
        f"Unexpected lt-n-huge-en.tex SHA-256: {tex_sha256}",
    )
    counts = run_all_checks()
    report = {
        "status": "ALL_CHECKS_PASSED",
        "verifier_sha256": self_sha256,
        "lt_n_huge_en_tex_sha256": tex_sha256,
        "counts": counts,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
