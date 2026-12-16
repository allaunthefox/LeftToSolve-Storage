#!/usr/bin/env python3
"""
Exact, zero-assert, zero-float falsification and consistency verifier for
Rogerhu12/math-preprints (`laver-tables/lt-n-huge-en.tex`) and the companion
zero-Mathlib (`Init`-only) Lean 4 formalization `LaverMetatheoryCore`.

Byte-identical output under `python3 -B` and `python3 -B -O`.
"""

import ast
import hashlib
import pathlib
import sys


class VerificationFailure(RuntimeError):
    """Raised immediately when any positive check or negative control fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationFailure(msg)


# ---------------------------------------------------------------------------
# 1. Exact Laver Table Arithmetic, Low-Bit Insertion (§10), Square Scaling (§11)
# ---------------------------------------------------------------------------

def build_laver_table(level: int) -> list[list[int]]:
    """
    Build classical Laver table A_{level} of size M = 2^level using 1..M
    with M represented by 0 (`introduction.tex` lines 25-30, `tables.tex` Lemma 3.1).
    Returns a (M) x (M) table indexed by residue 0..M-1 where 0 denotes 2^level.
    """
    m = 1 << level
    tbl = [[0] * m for _ in range(m)]
    # Row 0 (denoting 2^level) is the identity: 0 * y = y
    for y in range(m):
        tbl[0][y] = y
    # Construct rows m-1 down to 1 using a * 1 = (a + 1) mod m, a * (b + 1) = (a * b) * (a + 1)
    for a in range(m - 1, 0, -1):
        tbl[a][1 % m] = (a + 1) % m
        for b in range(1, m):
            nxt = (b + 1) % m
            ab = tbl[a][b % m]
            a1 = (a + 1) % m
            tbl[a][nxt] = tbl[ab][a1]
    return tbl


def row_period(tbl: list[list[int]], a: int) -> int:
    m = len(tbl)
    a_mod = a % m
    for col in range(1, m + 1):
        if tbl[a_mod][col % m] == 0:
            return col
    raise VerificationFailure(f"No period found for row {a}")


def v_trunc(s: int, x: int) -> int:
    if x == 0:
        return s
    c = 0
    val = x
    while c < s and (val & 1) == 0:
        val >>= 1
        c += 1
    return c


def j_action(tbl: list[list[int]], s: int, a: int, t: int) -> int:
    if t >= s:
        return s
    m = 1 << s
    y = (1 << t) % m
    return v_trunc(s, tbl[a % m][y])


def verify_suite_1_laver_and_scaling() -> tuple[int, int]:
    checks = 0
    neg_controls = 0

    # Build A_1 .. A_5 and check classical periods p_1..p_5 = 1, 2, 4, 4, 8 (OEIS A098820)
    expected_p = {1: 1, 2: 2, 3: 4, 4: 4, 5: 8}
    tables: dict[int, list[list[int]]] = {}
    for s in range(1, 6):
        tbl = build_laver_table(s)
        tables[s] = tbl
        p_s = row_period(tbl, 1)
        require(p_s == expected_p[s], f"A_{s} period mismatch: {p_s} != {expected_p[s]}")
        checks += 1

    # Exhaustive left-distributivity & row action laws (3.2)-(3.4) on A_1..A_4
    for s in range(1, 5):
        tbl = tables[s]
        m = 1 << s
        for a in range(m):
            for b in range(m):
                for c in range(m):
                    lhs = tbl[a][tbl[b][c]]
                    rhs = tbl[tbl[a][b]][tbl[a][c]]
                    require(lhs == rhs, f"Distributivity failed in A_{s} at ({a},{b},{c})")
                    checks += 1
        # Check (3.2): (J_a |> J_b)(J_a(t)) == (J_a J_b)(t) and c_{J_a |> J_b} == J_a(c_{J_b})
        for a in range(m):
            for b in range(m):
                ab = tbl[a][b]
                comp = (tbl[a][(b + 1) % m] - 1) % m
                c_b = v_trunc(s, b)
                c_ab = v_trunc(s, ab)
                require(c_ab == j_action(tbl, s, a, c_b), f"Crit eq (3.2) failed in A_{s}")
                checks += 1
                for t in range(s + 1):
                    ja_t = j_action(tbl, s, a, t)
                    lhs = j_action(tbl, s, ab, ja_t)
                    rhs = j_action(tbl, s, comp, t)
                    require(lhs == rhs, f"Action eq (3.2) failed in A_{s}")
                    checks += 1

    # Exhaustive check of Low-Bit Insertion Lemma 10.2 (`insertion.tex` Eq. 10.1) for l <= 5
    for l in range(1, 6):
        tbl = tables[l]
        m = 1 << l
        for t in range(0, l + 1):
            d_val = 1 << t
            for n_exp in range(0, l + 1):
                n_pow = 1 << n_exp
                if t % n_pow != 0:
                    continue
                for k_mult in range(0, m // d_val):
                    k_row = (k_mult * d_val) % m
                    a_row = (k_row + d_val - 1) % m
                    r_per = row_period(tbl, a_row)
                    if r_per <= n_pow:
                        for w in range(r_per):
                            for j_col in range(1, d_val + 1):
                                col = (d_val * w + j_col) % m
                                lhs = tbl[k_row][col]
                                aw1 = tbl[a_row][(w + 1) % m]
                                rhs = (aw1 - d_val + j_col) % m
                                require(
                                    lhs == rhs,
                                    f"Insertion Lemma 10.2 failed at l={l}, t={t}, N={n_pow}, K={k_row}",
                                )
                                checks += 1
                        require(
                            row_period(tbl, k_row) == d_val * r_per,
                            f"Insertion period failed at l={l}, K={k_row}",
                        )
                        checks += 1

    # Square Scaling Lemma 11.1 (`scaling.tex`): for m=0 => N=2, l=5 (> N^2=4):
    # J_{2^N - 2}(i) = N*i for 0 <= i <= N (here row index 2^2 - 2 = 2 in A_5)
    tbl5 = tables[5]
    n0 = 2
    scale_row = (1 << n0) - 2  # row 2
    for i in range(n0 + 1):
        got = j_action(tbl5, 5, scale_row, i)
        require(got == n0 * i, f"Square scaling failed at N=2, i={i}: got {got}")
        checks += 1

    # Negative Control NC-1: Corrupt scaling row 2^N - 2 -> 2^N - 3 (row 1 in A_5)
    corrupt_row = (1 << n0) - 3
    all_matched_corrupt = True
    for i in range(n0 + 1):
        if j_action(tbl5, 5, corrupt_row, i) != n0 * i:
            all_matched_corrupt = False
            break
    require(not all_matched_corrupt, "NC-1 failed: corrupted scaling row 2^N-3 unexpectedly passed")
    neg_controls += 1

    return checks, neg_controls


# ---------------------------------------------------------------------------
# 2. Section 9 Non-Well-Founded Label-Segment Bisimulation & W-Quotient Audit
# ---------------------------------------------------------------------------

def verify_suite_2_bisimulation_quotient() -> tuple[int, int]:
    checks = 0
    neg_controls = 0

    # Build an explicit non-well-founded finite segment B0 (0..7) inside B1 (0..10):
    #   0 : empty {}
    #   1 : duplicate empty {}
    #   2 : {0}         (represents {{}})
    #   3 : {0, 1}      (duplicate representation of {{}}!)
    #   4 : {1, 2}      (represents {{}, {{}}})
    #   5 : {2}         (represents {{{}}}, captured subset of 4^circ!)
    #   6 : {6}         (ill-founded self-loop!)
    #   7 : {0, 6}      (ill-founded because member 6 is ill-founded!)
    # In B1 \ B0:
    #   8 : {0, 1, 2, 3, 4, 5, 6, 7} = U0 (universal row for B0!)
    #   9 : {0, 1, 2, 3, 4, 5}       = y0 (W-filtered U0, representing Y0!)
    #  10 : {3}                      (subset in B1 of [4] = {{}, {{}}}, using 3 ~ 2!)
    eps_map: dict[int, set[int]] = {
        0: set(),
        1: set(),
        2: {0},
        3: {0, 1},
        4: {1, 2},
        5: {2},
        6: {6},
        7: {0, 6},
        8: {0, 1, 2, 3, 4, 5, 6, 7},
        9: {0, 1, 2, 3, 4, 5},
        10: {3},
    }
    b0 = list(range(8))
    b1 = list(range(11))

    def compute_w_by_bad_rows(domain: list[int]) -> set[int]:
        """Exact bad-row definition from `quotient.tex` lines 70-74 over subsets s of domain."""
        n = len(domain)
        bad_union: set[int] = set()
        for mask in range(1, 1 << n):
            s = {domain[idx] for idx in range(n) if (mask >> idx) & 1}
            is_bad = True
            for v in s:
                if not any((u in s) for u in eps_map[v] if u in domain):
                    is_bad = False
                    break
            if is_bad:
                bad_union |= s
        return set(domain) - bad_union

    w_b0 = compute_w_by_bad_rows(b0)
    w_b1 = compute_w_by_bad_rows(b1)

    require(w_b0 == {0, 1, 2, 3, 4, 5}, f"Unexpected W^{{B0}}: {w_b0}")
    require(w_b1 == {0, 1, 2, 3, 4, 5, 9, 10}, f"Unexpected W^{{B1}}: {w_b1}")
    # Check elementary agreement W^{B1} cap B0 == W^{B0}
    require((w_b1 & set(b0)) == w_b0, "Elementary agreement of W between B0 and B1 failed")
    checks += 3

    # Greatest bisimulation ~ on B1 (coinductive fixed point)
    sim: set[tuple[int, int]] = {(x, y) for x in b1 for y in b1}
    changed = True
    while changed:
        changed = False
        next_sim: set[tuple[int, int]] = set()
        for x, y in sim:
            ok_fwd = all(any((v, w) in sim for w in eps_map[y]) for v in eps_map[x])
            ok_bwd = all(any((v, w) in sim for v in eps_map[x]) for w in eps_map[y])
            if ok_fwd and ok_bwd:
                next_sim.add((x, y))
            else:
                changed = True
        sim = next_sim

    # Check (0 ~ 1), (2 ~ 3), and (10 ~ 5) even though 10={3} and 5={2}!
    require((0, 1) in sim and (2, 3) in sim and (10, 5) in sim, "Expected bisimulation pairs missing")
    checks += 1

    # Check Equation (9.1) and W-invariance across ALL pairs in B1 x B1
    for x in b1:
        for y in b1:
            lhs = (x, y) in sim
            rhs_fwd = all(any((v, w) in sim for w in eps_map[y]) for v in eps_map[x])
            rhs_bwd = all(any((v, w) in sim for v in eps_map[x]) for w in eps_map[y])
            require(lhs == (rhs_fwd and rhs_bwd), f"Eq (9.1) failed at ({x},{y})")
            if lhs:
                require((x in w_b1) == (y in w_b1), f"W-invariance failed at ({x},{y})")
            checks += 2

    # Check Lemma 9.2 Power-Set capture (`quotient.tex` lines 149-159) for [4] in B0 and [10] subseteq [4] in B1:
    # Subclass of 4^circ = {1, 2} matching 10^circ = {3} up to ~ in B1 is {u in {1, 2} : exists v in {3}, u ~ v} = {2} = 5^circ!
    captured = {u for u in eps_map[4] if any((u, v) in sim for v in eps_map[10])}
    require(captured == eps_map[5], f"Power-set capture on 4^circ produced {captured} != {eps_map[5]}")
    require((5, 10) in sim, "Captured B0-representative 5 is not bisimilar to B1-subset 10")
    checks += 2

    # Negative Control NC-2: Unfiltered U0 (label 8, containing ill-founded 6={6}) violates Foundation
    # Specifically, for the non-empty subcollection {6} inside 8^circ, 6 in 6^circ has no disjoint member!
    unfiltered_members = eps_map[8]
    require(6 in unfiltered_members and 6 in eps_map[6], "Setup check for NC-2")
    foundation_holds_on_cycle = any(
        all((u, m) not in sim and all((u, w) not in sim for w in eps_map[m]) for u in {6})
        for m in {6}
    )
    require(not foundation_holds_on_cycle, "NC-2 failed: Foundation unexpectedly held on non-W cycle")
    neg_controls += 1

    # Negative Control NC-3: If comprehension on x^circ = 4^circ = {1, 2} were restricted to syntactic
    # equality `u in z^circ` WITHOUT bisimulation matching `u ~ v` (for z = 10 with 10^circ = {3}),
    # then {u in {1, 2} : u in {3}} = empty = 0^circ, and 0 !~ 10!
    naive_intersection = eps_map[4] & eps_map[10]
    require(naive_intersection == eps_map[0], "NC-3 setup failed")
    require((0, 10) not in sim, "NC-3 failed: naive intersection without bisimulation unexpectedly matched [10]")
    neg_controls += 1

    return checks, neg_controls


# ---------------------------------------------------------------------------
# 3. Section 13 Depth-Indexed Stage Truth L_i & Cut-Free Refutation Audit
# ---------------------------------------------------------------------------

# Formula AST tuples:
# ("eq", t1, t2), ("neq", t1, t2), ("mem", t1, t2), ("nmem", t1, t2),
# ("conj", A, B), ("disj", A, B), ("ex", x, B), ("all", x, B)
# Terms: ("var", v) or ("j", sub)

def eval_term(j_fn, env: dict[int, int], term) -> int:
    kind = term[0]
    if kind == "var":
        return env.get(term[1], 0)
    if kind == "j":
        return j_fn(eval_term(j_fn, env, term[1]))
    raise VerificationFailure(f"Unknown term {term}")


def dual_form(form):
    k = form[0]
    if k == "eq":
        return ("neq", form[1], form[2])
    if k == "neq":
        return ("eq", form[1], form[2])
    if k == "mem":
        return ("nmem", form[1], form[2])
    if k == "nmem":
        return ("mem", form[1], form[2])
    if k == "conj":
        return ("disj", dual_form(form[1]), dual_form(form[2]))
    if k == "disj":
        return ("conj", dual_form(form[1]), dual_form(form[2]))
    if k == "ex":
        return ("all", form[1], dual_form(form[2]))
    if k == "all":
        return ("ex", form[1], dual_form(form[2]))
    raise VerificationFailure(f"Unknown form {form}")


def eval_l_stage(ranks: list[list[int]], h: int, i: int, mem_fn, j_fn, form, env: dict[int, int]) -> bool:
    if i > h:
        return True
    k = form[0]
    if k == "eq":
        return eval_term(j_fn, env, form[1]) == eval_term(j_fn, env, form[2])
    if k == "neq":
        return eval_term(j_fn, env, form[1]) != eval_term(j_fn, env, form[2])
    if k == "mem":
        return mem_fn(eval_term(j_fn, env, form[1]), eval_term(j_fn, env, form[2]))
    if k == "nmem":
        return not mem_fn(eval_term(j_fn, env, form[1]), eval_term(j_fn, env, form[2]))
    if k == "conj":
        return eval_l_stage(ranks, h, i, mem_fn, j_fn, form[1], env) and eval_l_stage(
            ranks, h, i, mem_fn, j_fn, form[2], env
        )
    if k == "disj":
        return eval_l_stage(ranks, h, i, mem_fn, j_fn, form[1], env) or eval_l_stage(
            ranks, h, i, mem_fn, j_fn, form[2], env
        )
    if k == "ex":
        x, body = form[1], form[2]
        for w in ranks[i + 1]:
            env2 = dict(env)
            env2[x] = w
            if eval_l_stage(ranks, h, i + 1, mem_fn, j_fn, body, env2):
                return True
        return False
    if k == "all":
        x, body = form[1], form[2]
        for st in range(i, h + 1):
            for w in ranks[st]:
                env2 = dict(env)
                env2[x] = w
                if not eval_l_stage(ranks, h, st, mem_fn, j_fn, body, env2):
                    return False
        return True
    raise VerificationFailure(f"Unknown form {form}")


def eval_full(universe: list[int], mem_fn, j_fn, form, env: dict[int, int]) -> bool:
    k = form[0]
    if k == "eq":
        return eval_term(j_fn, env, form[1]) == eval_term(j_fn, env, form[2])
    if k == "neq":
        return eval_term(j_fn, env, form[1]) != eval_term(j_fn, env, form[2])
    if k == "mem":
        return mem_fn(eval_term(j_fn, env, form[1]), eval_term(j_fn, env, form[2]))
    if k == "nmem":
        return not mem_fn(eval_term(j_fn, env, form[1]), eval_term(j_fn, env, form[2]))
    if k == "conj":
        return eval_full(universe, mem_fn, j_fn, form[1], env) and eval_full(
            universe, mem_fn, j_fn, form[2], env
        )
    if k == "disj":
        return eval_full(universe, mem_fn, j_fn, form[1], env) or eval_full(
            universe, mem_fn, j_fn, form[2], env
        )
    if k == "ex":
        x, body = form[1], form[2]
        return any(eval_full(universe, mem_fn, j_fn, body, {**env, x: w}) for w in universe)
    if k == "all":
        x, body = form[1], form[2]
        return all(eval_full(universe, mem_fn, j_fn, body, {**env, x: w}) for w in universe)
    raise VerificationFailure(f"Unknown form {form}")


def verify_suite_3_stage_truth() -> tuple[int, int]:
    checks = 0
    neg_controls = 0

    # Finite transitive rank chain A_0 subset A_1 subset A_2 subset A_3 subset U (h = 2, d = 1)
    # with mem(x, y) := x < y and j(x) := min(x + 2, 11), where A_i = [0 .. 2 + 2*i)
    h = 2
    ranks = [list(range(0, 2 + 2 * i)) for i in range(h + 2)]  # sizes: 2, 4, 6, 8
    universe = list(range(12))
    mem_fn = lambda x, y: x < y
    j_fn = lambda x: x + 2 if x + 2 < 11 else 11

    # Test formulas (literals, existential, universal, bounded-j existential & universal)
    f_nontriv = ("ex", 0, ("neq", ("j", ("var", 0)), ("var", 0)))
    f_contrad = (
        "conj",
        ("ex", 0, ("eq", ("j", ("var", 0)), ("var", 0))),
        ("all", 1, ("neq", ("j", ("var", 1)), ("var", 1))),
    )
    f_bd_ex = (
        "ex",
        1,
        ("conj", ("mem", ("var", 1), ("j", ("var", 0))), ("neq", ("var", 1), ("var", 0))),
    )
    f_bd_all = (
        "all",
        1,
        ("disj", ("nmem", ("var", 1), ("j", ("var", 0))), ("mem", ("var", 1), ("j", ("j", ("var", 0))))),
    )

    test_forms = [f_nontriv, f_contrad, f_bd_ex, f_bd_all, dual_form(f_bd_ex)]

    # 1. Monotonicity check: L_i => L_{i+1} across all assignments in A_0
    for f in test_forms:
        for v0 in ranks[0]:
            env = {0: v0}
            vals = [eval_l_stage(ranks, h, i, mem_fn, j_fn, f, env) for i in range(h + 2)]
            for i in range(h + 1):
                if vals[i]:
                    require(vals[i + 1], f"Monotonicity L_{i} => L_{i+1} failed on {f}")
                checks += 1

    # 2. Nontriviality passes L_0; contradictory refutable root fails L_0 (when h >= 3; check h=3!)
    require(eval_l_stage(ranks, h, 0, mem_fn, j_fn, f_nontriv, {}), "Nontriviality failed L_0")
    ranks_h3 = [list(range(0, 2 + 2 * i)) for i in range(5)]
    require(
        not eval_l_stage(ranks_h3, 3, 0, mem_fn, j_fn, f_contrad, {}),
        "Refutable contradiction of tree-height 3 unexpectedly passed L_0 at h=3",
    )
    checks += 2

    # 3. Bounded-j soundness: for parameters in A_i (i <= h) and j-depth <= 1 (f_bd_ex),
    # full truth implies L_i
    for i in range(h + 1):
        for v0 in ranks[i]:
            env = {0: v0}
            if eval_full(universe, mem_fn, j_fn, f_bd_ex, env):
                require(
                    eval_l_stage(ranks, h, i, mem_fn, j_fn, f_bd_ex, env),
                    f"Bounded-j soundness failed at stage {i}, v0={v0}",
                )
            checks += 1

    # Negative Control NC-4a: When h = 0 (strictly smaller than refutation tree height 3!),
    # L_{h+1} = L_1 = True allows f_contrad to pass L_0 — proving `T.height <= h` is load-bearing!
    ranks_h0 = [list(range(0, 2 + 2 * i)) for i in range(2)]
    passed_when_h_too_small = eval_l_stage(ranks_h0, 0, 0, mem_fn, j_fn, f_contrad, {})
    require(
        passed_when_h_too_small,
        "NC-4a failed: expected L_0 to pass when h=0 < tree height 3",
    )
    neg_controls += 1

    # Negative Control NC-4b: If a formula uses j^2 (depth 2 > d=1) where j_big2(0)=4, j_big2^2(0)=8,
    # then exists w in j^2(0), w notin j(0) is TRUE in U (witness w=4), yet FAILS L_0 because A_1={0,1,2,3}!
    j_big2 = lambda x: x + 4 if x + 4 < 11 else 11
    f_overflow_d2 = (
        "ex",
        1,
        (
            "conj",
            ("mem", ("var", 1), ("j", ("j", ("var", 0)))),
            ("nmem", ("var", 1), ("j", ("var", 0))),
        ),
    )
    full_ok = eval_full(universe, mem_fn, j_big2, f_overflow_d2, {0: 0})
    stage0_ok = eval_l_stage(ranks, h, 0, mem_fn, j_big2, f_overflow_d2, {0: 0})
    require(full_ok and (not stage0_ok), "NC-4b failed: rank-step overflow was not rejected by L_0")
    neg_controls += 1

    return checks, neg_controls


# ---------------------------------------------------------------------------
# 4. Static AST & Forbidden-Token Self-Audit (Lean 4 files + this Python script)
# ---------------------------------------------------------------------------

def verify_suite_4_source_hygiene(lean_root: pathlib.Path, self_path: pathlib.Path) -> tuple[int, dict[str, str]]:
    checks = 0
    hashes: dict[str, str] = {}

    # Check Python script AST: zero `ast.Assert` and zero `float` constants or `float(...)` calls
    py_bytes = self_path.read_bytes()
    hashes[self_path.name] = hashlib.sha256(py_bytes).hexdigest()
    tree = ast.parse(py_bytes.decode("utf-8"), filename=str(self_path))
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "Forbidden Python `assert` found in verifier AST")
        if isinstance(node, ast.Constant):
            require(not isinstance(node.value, float), "Forbidden float literal found in verifier AST")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            require(node.func.id != "float", "Forbidden `float(...)` call found in verifier AST")
        checks += 1

    # Check Lean 4 files for forbidden tokens outside comments
    core_lean_files = [
        lean_root / "lakefile.toml",
        lean_root / "lean-toolchain",
        lean_root / "LaverMetatheoryCore.lean",
        lean_root / "LaverMetatheoryCore" / "QuotientZF.lean",
        lean_root / "LaverMetatheoryCore" / "StageTruthCut.lean",
        lean_root / "ParanoidReplay.lean",
    ]
    forbidden_core_words = ["sorry", "admit", "native_decide", "@[extern", "unsafe ", "axiom ", "opaque "]

    for path in core_lean_files:
        require(path.is_file(), f"Missing expected package file: {path}")
        raw = path.read_bytes()
        rel = str(path.relative_to(lean_root))
        hashes[rel] = hashlib.sha256(raw).hexdigest()
        checks += 1

        if path.name in ("QuotientZF.lean", "StageTruthCut.lean", "LaverMetatheoryCore.lean"):
            text = raw.decode("utf-8")
            # Strip line comments `-- ...` and block comments `/- ... -/`
            cleaned_lines = []
            in_block = 0
            i = 0
            n = len(text)
            buf = []
            while i < n:
                if i + 1 < n and text[i] == "/" and text[i + 1] == "-":
                    in_block += 1
                    i += 2
                    continue
                if in_block > 0 and i + 1 < n and text[i] == "-" and text[i + 1] == "/":
                    in_block -= 1
                    i += 2
                    continue
                if in_block == 0:
                    if i + 1 < n and text[i] == "-" and text[i + 1] == "-":
                        while i < n and text[i] != "\n":
                            i += 1
                        continue
                    buf.append(text[i])
                i += 1
            code_only = "".join(buf)
            for bad in forbidden_core_words:
                require(bad not in code_only, f"Forbidden token `{bad}` found in {rel}")
                checks += 1
            require("Mathlib" not in code_only, f"Forbidden Mathlib import in {rel}")
            checks += 1

    return checks, hashes


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    lean_root = (
        pathlib.Path(sys.argv[1]).resolve()
        if len(sys.argv) > 1
        else self_path.parent
    )

    c1, nc1 = verify_suite_1_laver_and_scaling()
    c2, nc2 = verify_suite_2_bisimulation_quotient()
    c3, nc3 = verify_suite_3_stage_truth()
    c4, hashes = verify_suite_4_source_hygiene(lean_root, self_path)

    total_checks = c1 + c2 + c3 + c4
    total_nc = nc1 + nc2 + nc3

    print("PASS: verify_laver_metatheory_audit.py completed all exact checks and negative controls")
    print(f"  suite_1_laver_insertion_scaling_checks = {c1} (negative_controls = {nc1})")
    print(f"  suite_2_bisimulation_zf_quotient_checks = {c2} (negative_controls = {nc2})")
    print(f"  suite_3_stage_truth_refutation_checks = {c3} (negative_controls = {nc3})")
    print(f"  suite_4_ast_and_lean_hygiene_checks = {c4}")
    print(f"  total_exact_checks = {total_checks}")
    print(f"  total_negative_controls = {total_nc}/5")
    for k in sorted(hashes):
        print(f"  sha256[{k}] = {hashes[k]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
