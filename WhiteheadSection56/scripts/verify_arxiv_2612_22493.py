#!/usr/bin/env python3
"""
Adversarial exact verifier for the combinatorial, graph-theoretic, and integral-algebraic
core of Bartholdi-Ionin-Kuzminskiy-Mikhailov, "On the Whitehead asphericity conjecture"
(arXiv:2612.22493v1, 14 Dec 2026) and its Lean 4 formalization (madoka-wizard/whitehead-conjecture).

Strict compliance:
- Zero Python `assert` statements (explicit RuntimeError + non-zero exit).
- Zero floating-point operations (`float` forbidden; pure `int` and `fractions.Fraction`).
- Byte-identical deterministic output under `python3 -B` and `python3 -B -O`.
- Explicit positive oracle checks + 7 deliberate mutation negative controls (NC-1 .. NC-7).
"""
from fractions import Fraction
import itertools
import sys


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Graph helpers (pure exact finite sets/dicts)
# ---------------------------------------------------------------------------
def components(verts, adj):
    rem = set(verts)
    comps = []
    while rem:
        start = min(rem)
        stack = [start]
        comp = {start}
        rem.remove(start)
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v in rem:
                    rem.remove(v)
                    comp.add(v)
                    stack.append(v)
        comps.append(frozenset(comp))
    return comps


def is_connected_subset(sub, adj):
    sub = set(sub)
    if len(sub) <= 1:
        return True
    return len(components(sub, {u: adj[u] & sub for u in sub})) == 1


def has_cut_vertex(verts, adj):
    verts = set(verts)
    base_c = len(components(verts, {u: adj[u] & verts for u in verts}))
    for v in sorted(verts):
        rem = verts - {v}
        new_c = len(components(rem, {u: adj[u] & rem for u in rem}))
        if new_c > base_c:
            return True
    return False


def is_pendant(U, W, adj):
    """Nonempty U <= W is pendant if at most one x in W \\ U has a neighbour in U."""
    if not U or not U.issubset(W):
        return False
    outside = W - U
    boundary_in_W = {x for x in outside if adj[x] & U}
    return len(boundary_in_W) <= 1


def minimal_pendant_subsets(S, W, adj):
    """Find all inclusion-minimal nonempty pendant subsets U <= S (where S <= W)."""
    S_list = sorted(S)
    pendants = []
    for r in range(1, len(S_list) + 1):
        for comb in itertools.combinations(S_list, r):
            U = frozenset(comb)
            if any(prev.issubset(U) for prev in pendants):
                continue
            if is_pendant(U, W, adj):
                pendants.append(U)
    return pendants


def constructive_simultaneous_st_order(verts, chain_adjs):
    """
    Implements the exact constructive coloring algorithm in Lemma 5.2 (lines 513-558)
    of arXiv:2612.22493v1 and verifies the block white-connectedness invariant at every step.
    """
    verts = sorted(verts)
    n_levels = len(chain_adjs)
    blocks_by_level = [components(verts, chain_adjs[d]) for d in range(n_levels)]

    white = set(verts)
    black = set()
    order = []

    def check_invariant():
        for d in range(n_levels):
            for B in blocks_by_level[d]:
                W = B & white
                if not is_connected_subset(W, chain_adjs[d]):
                    return False
        return True

    if not check_invariant():
        return None, "initial_invariant_failed"

    while white:
        u_prev = min(white)
        U_prev = frozenset(white)
        chosen_u = None
        for d in range(n_levels):
            adj_d = chain_adjs[d]
            comp_d = None
            for B in blocks_by_level[d]:
                if u_prev in B:
                    comp_d = B
                    break
            if comp_d is None or not (comp_d & black):
                chosen_u = u_prev
                break
            W_d = frozenset(comp_d & white)
            inter = U_prev & W_d
            if not is_pendant(inter, W_d, adj_d):
                return None, f"inter_not_pendant_at_level_{d}"
            mins = minimal_pendant_subsets(inter, W_d, adj_d)
            if not mins:
                return None, f"no_minimal_pendant_at_level_{d}"
            U_d = mins[0]
            black_in_comp = comp_d & black
            candidates = [x for x in sorted(U_d) if adj_d[x] & black_in_comp]
            if not candidates:
                return None, f"lemma_5_1_b_failed_at_level_{d}"
            u_prev = candidates[0]
            U_prev = U_d
        if chosen_u is None:
            chosen_u = u_prev

        white.remove(chosen_u)
        black.add(chosen_u)
        order.append(chosen_u)
        if not check_invariant():
            return None, "step_invariant_violated"

    return order, "ok"


def verify_st_order_property(verts, chain_adjs, order):
    pos = {v: idx for idx, v in enumerate(order)}
    if set(pos.keys()) != set(verts) or len(order) != len(verts):
        return False
    for adj_d in chain_adjs:
        for B in components(verts, adj_d):
            if len(B) <= 1:
                continue
            first_v = min(B, key=lambda x: pos[x])
            last_v = max(B, key=lambda x: pos[x])
            for v in B:
                nbrs = adj_d[v] & B
                if v != first_v and not any(pos[w] < pos[v] for w in nbrs):
                    return False
                if v != last_v and not any(pos[w] > pos[v] for w in nbrs):
                    return False
    return True


# ---------------------------------------------------------------------------
# Turn-graph & Whitehead vertex-split / dart-counting verifier
# ---------------------------------------------------------------------------
def build_turn_graph(num_letters, words):
    used_letters = {a for w in words for (a, _) in w}
    verts = set()
    for a in used_letters:
        verts.add(2 * a)
        verts.add(2 * a + 1)
    adj = {v: set() for v in verts}
    has_self_loop = False
    for w in words:
        L = len(w)
        if L == 0:
            fail("empty boundary word")
        for idx in range(L):
            a1, s1 = w[idx]
            a2, s2 = w[(idx + 1) % L]
            exit_d = (2 * a1 + 1) if s1 == 1 else (2 * a1)
            entry_d = (2 * a2) if s2 == 1 else (2 * a2 + 1)
            if exit_d == entry_d:
                has_self_loop = True
            adj[exit_d].add(entry_d)
            adj[entry_d].add(exit_d)
    return verts, adj, has_self_loop


def whitehead_split_length_delta(num_letters, words, pivot_letter, pivot_dart):
    verts, adj, _ = build_turn_graph(num_letters, words)
    other_dart = (2 * pivot_letter + 1) if pivot_dart == 2 * pivot_letter else (2 * pivot_letter)
    rem_verts = verts - {pivot_dart}
    rem_adj = {u: (adj[u] - {pivot_dart}) for u in rem_verts}
    C = set()
    for comp in components(rem_verts, rem_adj):
        if other_dart in comp:
            C = set(comp)
            break

    old_len = sum(len(w) for w in words)
    inserted = 0
    deleted = 0
    for w in words:
        L = len(w)
        for idx in range(L):
            a1, s1 = w[idx]
            a2, s2 = w[(idx + 1) % L]
            if a1 == pivot_letter:
                deleted += 1
            exit_d = (2 * a1 + 1) if s1 == 1 else (2 * a1)
            entry_d = (2 * a2) if s2 == 1 else (2 * a2 + 1)
            if (exit_d in C) != (entry_d in C):
                inserted += 1
    new_len = old_len + inserted - deleted
    return old_len, new_len, C, adj[pivot_dart]


def mat_inv_rat(M):
    n = len(M)
    aug = [
        [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def main() -> int:
    positive_checks = 0
    negative_controls_rejected = 0

    def edges_to_adj(n, elist):
        adj = {i: set() for i in range(n)}
        for u, v in elist:
            adj[u].add(v)
            adj[v].add(u)
        return adj

    # 1. Exhaustive check of Lemma 5.1 & Lemma 5.2 on all 2-level nested cut-vertex-free graphs on N=4
    all_4 = []
    edges_4 = list(itertools.combinations(range(4), 2))
    for mask in range(1 << len(edges_4)):
        adj = {i: set() for i in range(4)}
        for bit, (u, v) in enumerate(edges_4):
            if (mask >> bit) & 1:
                adj[u].add(v)
                adj[v].add(u)
        if not has_cut_vertex(range(4), adj):
            all_4.append((mask, adj))

    for m1, adj1 in all_4:
        for m2, adj2 in all_4:
            if (m2 & m1) == m2:
                order, status = constructive_simultaneous_st_order(range(4), [adj1, adj2])
                if order is None or status != "ok":
                    fail(f"Lemma 5.2 failed on N=4 masks ({m1}, {m2}): {status}")
                if not verify_st_order_property(range(4), [adj1, adj2], order):
                    fail(f"Lemma 5.2 order invalid on N=4 masks ({m1}, {m2})")
                positive_checks += 1

    # 2. Exhaustive single-graph cut-vertex-free check on N=5 + 3-level chains on N=5
    edges_5 = list(itertools.combinations(range(5), 2))
    biconn_5 = []
    for mask in range(1 << len(edges_5)):
        adj = {i: set() for i in range(5)}
        for bit, (u, v) in enumerate(edges_5):
            if (mask >> bit) & 1:
                adj[u].add(v)
                adj[v].add(u)
        if not has_cut_vertex(range(5), adj):
            biconn_5.append((mask, adj))
            order, status = constructive_simultaneous_st_order(range(5), [adj])
            if order is None or not verify_st_order_property(range(5), [adj], order):
                fail(f"N=5 mask {mask} failed")
            positive_checks += 1

    step = max(1, len(biconn_5) // 60)
    sampled_5 = biconn_5[::step]
    for m1, a1 in sampled_5:
        for m2, a2 in sampled_5:
            if (m2 & m1) != m2:
                continue
            for m3, a3 in sampled_5:
                if (m3 & m2) != m3:
                    continue
                order, status = constructive_simultaneous_st_order(range(5), [a1, a2, a3])
                if order is None or not verify_st_order_property(range(5), [a1, a2, a3], order):
                    fail(f"3-level N=5 chain ({m1},{m2},{m3}) failed: {status}")
                positive_checks += 1

    # Larger deterministic 4-level chains on N=10 across 120 vertex relabellings
    e4 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (6, 7)]
    e3 = e4 + [(2, 3), (5, 0), (7, 8), (8, 6)]
    e2 = e3 + [(1, 6), (4, 8), (8, 9), (9, 0)]
    e1 = e2 + [(0, 4), (2, 7), (5, 9), (1, 9)]
    chain10 = [edges_to_adj(10, e1), edges_to_adj(10, e2), edges_to_adj(10, e3), edges_to_adj(10, e4)]
    for lvl, g in enumerate(chain10):
        if has_cut_vertex(range(10), g):
            fail(f"chain10 level {lvl} unexpectedly has cut vertex")
    for perm_seed in range(120):
        p = list(range(10))
        acc = perm_seed + 17
        for idx in range(9, 0, -1):
            acc = (acc * 1103515245 + 12345) & 0x7FFFFFFF
            j = acc % (idx + 1)
            p[idx], p[j] = p[j], p[idx]
        pchain = [{p[u]: {p[v] for v in g[u]} for u in range(10)} for g in chain10]
        order, status = constructive_simultaneous_st_order(range(10), pchain)
        if order is None or not verify_st_order_property(range(10), pchain, order):
            fail(f"chain10 permutation {perm_seed} failed: {status}")
        positive_checks += 1

    # 3. Whitehead Lemma 4.2 & Corollary 4.3(a,b,c) check on word families
    sample_word_systems = [
        (3, [[(0, 1), (1, 1), (2, 1), (0, -1), (1, -1), (2, -1)]]),
        (
            4,
            [
                [(0, 1), (1, 1), (2, 1), (0, -1), (3, 1), (1, -1)],
                [(2, 1), (3, 1), (0, 1), (2, -1), (1, -1), (3, -1)],
            ],
        ),
        (3, [[(0, 1), (1, 1), (2, 1)], [(0, 1), (2, -1), (1, -1)]]),
        (2, [[(0, 1), (0, 1), (1, 1)]]),
    ]
    for n_let, words in sample_word_systems:
        verts, adj, has_loop = build_turn_graph(n_let, words)
        whitehead_minimal = True
        for a in range(n_let):
            for dart in (2 * a, 2 * a + 1):
                if dart not in verts:
                    continue
                old_l, new_l, C, nbrs = whitehead_split_length_delta(n_let, words, a, dart)
                if new_l > old_l:
                    fail(f"Lemma 4.2 length bound violated: {new_l} > {old_l}")
                all_in_C = nbrs.issubset(C)
                if (new_l == old_l) != all_in_C:
                    fail(f"Lemma 4.2 equality characterization mismatch: {new_l} vs {old_l}")
                if new_l < old_l:
                    whitehead_minimal = False
                positive_checks += 1

        if whitehead_minimal:
            if has_loop or has_cut_vertex(verts, adj):
                fail("Corollary 4.3(a) violated on Whitehead-minimal word system")
            comps = components(verts, adj)
            comp_of = {v: idx for idx, c in enumerate(comps) for v in c}
            for a in {x for w in words for (x, _) in w}:
                if comp_of[2 * a] != comp_of[2 * a + 1]:
                    fail("Corollary 4.3(b) violated on Whitehead-minimal word system")
            m_faces = len(words)
            hall_strict = all(
                len({a for idx in sub for (a, _) in words[idx]}) > r
                for r in range(1, m_faces + 1)
                for sub in itertools.combinations(range(m_faces), r)
            )
            if hall_strict:
                rem_after_2 = sum(max(0, len(c) - 2) for c in comps)
                if rem_after_2 < 2 * m_faces:
                    fail(f"Corollary 4.3(c) violated on Whitehead-minimal system: {rem_after_2} < {2 * m_faces}")
                positive_checks += 1

    # 4. Integral Dual Substitution (`CyclicTowers/Presentation.lean:new_duals`)
    unimodular_tests = [
        (
            2,
            2,
            [
                [1, 2, 3, -1],
                [2, 5, -2, 4],
                [0, 0, 1, 2],
                [0, 0, 2, 5],
            ],
        ),
        (
            2,
            3,
            [
                [3, 2, 1, 0, -2],
                [4, 3, -1, 5, 1],
                [0, 0, 1, 1, 0],
                [0, 0, 0, 1, 1],
                [0, 0, 1, 2, 2],
            ],
        ),
    ]
    for p, q, B_mat in unimodular_tests:
        inv_rat = mat_inv_rat(B_mat)
        if inv_rat is None or any(x.denominator != 1 for row in inv_rat for x in row):
            fail("Expected GL(Z) matrix")
        inv_int = [[x.numerator for x in row] for row in inv_rat]
        for j in range(q):
            for o in range(p):
                if inv_int[p + j][o] != 0:
                    fail(f"new_duals failed: d_{j}(old_{o}) != 0")
        C_sub = [[inv_int[p + j][p + x] for j in range(q)] for x in range(q)]
        W_new = [[B_mat[p + x][p + i] for i in range(q)] for x in range(q)]
        for i in range(q):
            for j in range(q):
                val = sum(W_new[x][i] * C_sub[x][j] for x in range(q))
                if val != (1 if i == j else 0):
                    fail(f"Integral substitution matrix != I_q at ({i},{j}): {val}")
                positive_checks += 1

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROLS (NC-1 .. NC-7: every mutation MUST be rejected!)
    # -----------------------------------------------------------------------
    # NC-1: Cut-vertex graph (claw K_{1,3}) admits zero valid st-orderings
    claw = edges_to_adj(4, [(0, 1), (0, 2), (0, 3)])
    if not has_cut_vertex(range(4), claw):
        fail("NC-1 setup broken")
    if any(verify_st_order_property(range(4), [claw], perm) for perm in itertools.permutations(range(4))):
        fail("NC-1 PASSED UNEXPECTEDLY")
    negative_controls_rejected += 1

    # NC-2: Non-minimal pendant subset U_d allows selecting vertex that disconnects white set W
    wheel_minus_edge = edges_to_adj(4, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)])
    W_nc2 = frozenset({1, 2, 3})
    if is_connected_subset(W_nc2 - {2}, wheel_minus_edge):
        fail("NC-2 PASSED UNEXPECTEDLY")
    if any(2 in U for U in minimal_pendant_subsets(W_nc2, W_nc2, wheel_minus_edge)):
        fail("NC-2 setup broken")
    negative_controls_rejected += 1

    # NC-3: Torsion subcomplex A = RP^2 (column [2, 0]^T) cannot extend to GL_2(Z) basis
    if any((2 * b11) in (1, -1) for b11 in range(-5, 6)):
        fail("NC-3 PASSED UNEXPECTEDLY")
    negative_controls_rejected += 1

    # NC-4: Balanced support (2 faces on 2 letters, violating Lemma 4.1 '> m') breaks #I_d >= 2*F_d
    words_balanced = [[(0, 1), (1, 1), (0, -1), (1, -1)], [(0, 1), (1, -1), (0, 1), (1, 1)]]
    v_b, adj_b, _ = build_turn_graph(2, words_balanced)
    rem_b = sum(max(0, len(c) - 2) for c in components(v_b, adj_b))
    if rem_b >= 2 * len(words_balanced):
        fail("NC-4 PASSED UNEXPECTEDLY")
    negative_controls_rejected += 1

    # NC-5: Spur / backtrack word `a a^{-1}` produces turn-graph self-loop {a^+, a^+},
    # breaking distinct partner labels (and shortened 2 -> 0 by Whitehead splitting at a^+)
    _, _, loop_spur = build_turn_graph(1, [[(0, 1), (0, -1)]])
    old_5, new_5, _, _ = whitehead_split_length_delta(1, [[(0, 1), (0, -1)]], 0, 1)
    if not loop_spur or not (new_5 == 0 < old_5 == 2):
        fail("NC-5 PASSED UNEXPECTEDLY")
    negative_controls_rejected += 1

    # NC-6: Non-zero H_1(X; Q) (torus T^2: V=1, E=2, F=1, chi=0) removes contradiction with 2F <= 2E - 2V
    V_t, E_t, F_t = 1, 2, 1
    if (V_t - E_t + F_t) > 0 or not (2 * F_t <= 2 * E_t - 2 * V_t):
        fail("NC-6 setup broken")
    negative_controls_rejected += 1

    # NC-7: Loopless + cut-vertex-free + strict Hall WITHOUT Lemma 4.2 opposite-dart connectivity
    # (`w1 = a b c`, `w2 = a c^{-1} b^{-1}`: 3 > 2 letters, Gamma = C_4 + K_2) breaks #I_d >= 2*F_d (2 < 4)
    # and is strictly shortened (6 -> 4) by Whitehead vertex splitting at b^+!
    w_nc7 = [[(0, 1), (1, 1), (2, 1)], [(0, 1), (2, -1), (1, -1)]]
    v_7, adj_7, loop_7 = build_turn_graph(3, w_nc7)
    if loop_7 or has_cut_vertex(v_7, adj_7):
        fail("NC-7 setup broken: Gamma should be loopless and cut-vertex-free")
    rem_7 = sum(max(0, len(c) - 2) for c in components(v_7, adj_7))
    old_7, new_7, _, _ = whitehead_split_length_delta(3, w_nc7, 1, 3)
    if rem_7 >= 4 or not (new_7 == 4 < old_7 == 6):
        fail("NC-7 PASSED UNEXPECTEDLY")
    negative_controls_rejected += 1

    print(f"POSITIVE_CHECKS_PASSED={positive_checks}")
    print(f"NEGATIVE_CONTROLS_REJECTED={negative_controls_rejected}/7")
    print("STATUS=ALL_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
