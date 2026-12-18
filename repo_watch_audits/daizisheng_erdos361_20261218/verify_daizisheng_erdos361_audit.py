#!/usr/bin/env python3
"""
Falsification-first exact computational & static Lean 4 audit verifier for:
  Repository: https://github.com/daizisheng/erdos-361
  Commit:     dc36695cea1b1511c37191a15508e228e2da02ea (paper ref 5b5bfaf57d3d5776b5a2466ebcf630b7050a56e2)
  Manuscript: Zhong Zhuang, Shisheng Li, Haijiao Cai, Xicheng Yang, arXiv:2612.28414 (Dec 2026)

Invariants enforced by built-in AST self-audit:
  - 0 Python `assert` statements (identical behavior under `python3 -B` and `python3 -B -O`)
  - 0 `float` literals
  - 0 `ast.Div` (`/`) floating-point division operators (pure `int` and `fractions.Fraction`)
"""

import ast
from fractions import Fraction
import hashlib
import json
import math
import os
import re
import subprocess
import sys


def fail(msg: str) -> None:
    sys.stderr.write(f"AUDIT_VERIFIER_FAIL: {msg}\n")
    sys.exit(1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def self_ast_audit(script_path: str) -> dict:
    with open(script_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=script_path)
    n_assert = 0
    n_float = 0
    n_div = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            n_assert += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float += 1
        elif isinstance(node, ast.Div):
            n_div += 1
    require(n_assert == 0, f"AST contains {n_assert} assert nodes")
    require(n_float == 0, f"AST contains {n_float} float literals")
    require(n_div == 0, f"AST contains {n_div} ast.Div operators")
    sha256_hex = hashlib.sha256(src.encode("utf-8")).hexdigest()
    return {
        "ast_assert_count": n_assert,
        "ast_float_count": n_float,
        "ast_div_count": n_div,
        "script_sha256": sha256_hex,
    }


def strip_lean_comments_and_strings(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def static_audit_repo(repo_dir: str) -> dict:
    require(os.path.isdir(repo_dir), f"Missing repo_dir: {repo_dir}")
    head_sha = subprocess.check_output(
        ["git", "-C", repo_dir, "rev-parse", "HEAD"], text=True
    ).strip()
    parent_sha = subprocess.check_output(
        ["git", "-C", repo_dir, "rev-parse", "HEAD~1"], text=True
    ).strip()
    diff_parent = subprocess.check_output(
        ["git", "-C", repo_dir, "diff", "--name-only", parent_sha, head_sha], text=True
    ).strip().splitlines()

    with open(os.path.join(repo_dir, "lean-toolchain"), "r", encoding="utf-8") as fh:
        toolchain = fh.read().strip()
    with open(os.path.join(repo_dir, "lake-manifest.json"), "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    mathlib_rev = ""
    for pkg in manifest.get("packages", []):
        if pkg.get("name") == "mathlib":
            mathlib_rev = pkg.get("rev", "")

    lean_files = []
    for root, _, files in os.walk(repo_dir):
        if ".git" in root.split(os.sep):
            continue
        for fn in files:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, fn), repo_dir)
                lean_files.append(rel)
    lean_files.sort()

    mod_to_path = {}
    for rel in lean_files:
        no_ext = rel[:-5]
        mod_name = no_ext.replace(os.sep, ".")
        mod_to_path[mod_name] = rel

    imports_map = {}
    total_loc = 0
    banned_tokens = [
        "s" + "orry",
        "s" + "orryAx",
        "admit",
        "axiom",
        "constant",
        "opaque",
        "partial",
        "unsafe",
        "native_decide",
        "implemented_by",
        "extern",
        "skipKernelTC",
    ]
    token_hits = {tok: [] for tok in banned_tokens}
    axiom_gate_calls = 0
    print_axioms_calls = 0
    import_pat = re.compile(
        r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
        flags=re.MULTILINE,
    )

    for mod_name, rel in mod_to_path.items():
        full_path = os.path.join(repo_dir, rel)
        with open(full_path, "r", encoding="utf-8") as fh:
            raw = fh.read()
        total_loc += len(raw.splitlines())
        cleaned = strip_lean_comments_and_strings(raw)

        imps = [m.group(1) for m in import_pat.finditer(cleaned)]
        imports_map[mod_name] = imps

        axiom_gate_calls += len(re.findall(r"\brequireStandardAxioms\b", cleaned))
        print_axioms_calls += len(re.findall(r"#print\s+axioms\b", cleaned))

        for tok in banned_tokens:
            for _ in re.finditer(rf"(?<![A-Za-z0-9_'.]){re.escape(tok)}(?![A-Za-z0-9_'])", cleaned):
                token_hits[tok].append(rel)

    for tok, hits in token_hits.items():
        require(len(hits) == 0, f"Banned token {tok} found in {hits}")

    visited = set()
    stack = ["Erdos361"]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        for imp in imports_map.get(cur, []):
            if imp in mod_to_path and imp not in visited:
                stack.append(imp)

    orphan_modules = sorted(set(mod_to_path.keys()) - visited)
    require(len(orphan_modules) == 0, f"Orphan Lean modules found: {orphan_modules}")

    packaging_files = {
        "has_LICENSE": os.path.exists(os.path.join(repo_dir, "LICENSE"))
        or os.path.exists(os.path.join(repo_dir, "LICENSE.md"))
        or os.path.exists(os.path.join(repo_dir, "LICENSE.txt")),
        "has_Challenge_lean": os.path.exists(os.path.join(repo_dir, "Challenge.lean")),
        "has_Solution_lean": os.path.exists(os.path.join(repo_dir, "Solution.lean")),
        "has_comparator_json": os.path.exists(os.path.join(repo_dir, "comparator.json")),
        "has_formalization_yaml": os.path.exists(os.path.join(repo_dir, "formalization.yaml")),
    }

    return {
        "head_sha": head_sha,
        "paper_pinned_sha": parent_sha,
        "diff_since_paper_sha": diff_parent,
        "lean_toolchain": toolchain,
        "mathlib_rev": mathlib_rev,
        "lean_module_count": len(lean_files),
        "reachable_from_root_count": len(visited),
        "orphan_modules": orphan_modules,
        "total_lean_loc": total_loc,
        "banned_token_counts": {k: len(v) for k, v in token_hits.items()},
        "requireStandardAxioms_occurrences": axiom_gate_calls,
        "print_axioms_occurrences": print_axioms_calls,
        "packaging_readiness": packaging_files,
    }


def oracle_powerset_brute_row(cap_n: int, max_target: int) -> list:
    best = [0] * (max_target + 1)
    total_masks = 1 << cap_n
    for mask in range(total_masks):
        card = mask.bit_count()
        elems = []
        for idx in range(cap_n):
            if (mask >> idx) & 1:
                elems.append(idx + 1)
        achieved = set()
        sub_total = 1 << card
        for sm in range(sub_total):
            s = 0
            for j in range(card):
                if (sm >> j) & 1:
                    s += elems[j]
            achieved.add(s)
        for target_n in range(max_target + 1):
            if card > best[target_n] and (target_n not in achieved):
                best[target_n] = card
    return best


def oracle_bitset_bnb(cap_n: int, target_n: int) -> int:
    if target_n == 0 or cap_n == 0:
        return 0
    trunc_mask = (1 << (target_n + 1)) - 1

    seed_sums = 1
    seed_card = 0
    for x in range(cap_n, 0, -1):
        ok_x = True
        if x <= target_n and ((seed_sums >> (target_n - x)) & 1) == 1:
            ok_x = False
        if ok_x:
            nxt_sums = (seed_sums | (seed_sums << x)) & trunc_mask
            if ((nxt_sums >> target_n) & 1) == 0:
                seed_sums = nxt_sums
                seed_card += 1
    best = seed_card

    def dfs(x: int, sums_mask: int, card: int) -> None:
        nonlocal best
        if card > best:
            best = card
        if x == 0 or card + x <= best:
            return
        can_take = True
        if x <= target_n and ((sums_mask >> (target_n - x)) & 1) == 1:
            can_take = False
        if can_take:
            nxt = (sums_mask | (sums_mask << x)) & trunc_mask
            dfs(x - 1, nxt, card + 1)
        if card + (x - 1) > best:
            dfs(x - 1, sums_mask, card)

    dfs(cap_n, 1, 0)
    return best


def is_prime(num: int) -> bool:
    if num < 2:
        return False
    if num == 2:
        return True
    if num % 2 == 0:
        return False
    d = 3
    while d * d <= num:
        if num % d == 0:
            return False
        d += 2
    return True


def is_prime_pow(num: int) -> bool:
    if num < 2:
        return False
    x = num
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            return x == 1
        p += 1
    return True


def snd_nondivisor(n: int) -> int:
    if n <= 0:
        return 0
    q = 1
    while n % q == 0:
        q += 1
    return q


def least_nondivisor_prime(n: int) -> int:
    require(n >= 1, "least_nondivisor_prime requires n >= 1")
    p = 2
    while True:
        if is_prime(p) and (n % p != 0):
            return p
        p += 1


def stair_exact(p: int, d: Fraction) -> Fraction:
    if p <= 1:
        return Fraction(0, 1)
    acc = Fraction(0, 1)
    for j in range(p - 1):
        term = d - Fraction(j, p - 1)
        if term > 0:
            acc += term
    return acc * Fraction(1, p)


def stair_corrupted_denom(p: int, d: Fraction) -> Fraction:
    if p <= 1:
        return Fraction(0, 1)
    acc = Fraction(0, 1)
    for j in range(p - 1):
        term = d - Fraction(j, p)
        if term > 0:
            acc += term
    return acc * Fraction(1, p)


def stair_corrupted_norm(p: int, d: Fraction) -> Fraction:
    if p <= 1:
        return Fraction(0, 1)
    acc = Fraction(0, 1)
    for j in range(p - 1):
        term = d - Fraction(j, p - 1)
        if term > 0:
            acc += term
    return acc * Fraction(1, p - 1)


def interval_union_measure_k(k: int, d: Fraction) -> Fraction:
    if d <= 0:
        return Fraction(0, 1)
    bound_num = d.numerator * (k + 1)
    max_j = bound_num // d.denominator
    if max_j * d.denominator == bound_num:
        max_j -= 1
    if max_j < 1:
        return Fraction(0, 1)

    segs = []
    for j in range(1, max_j + 1):
        lo = Fraction(j, k + 1)
        hi = Fraction(j, k)
        if hi > d:
            hi = d
        if hi > lo:
            segs.append((lo, hi))
    if not segs:
        return Fraction(0, 1)
    segs.sort()
    total = Fraction(0, 1)
    cur_lo, cur_hi = segs[0]
    for lo, hi in segs[1:]:
        if lo <= cur_hi:
            if hi > cur_hi:
                cur_hi = hi
        else:
            total += cur_hi - cur_lo
            cur_lo, cur_hi = lo, hi
    total += cur_hi - cur_lo
    return total


def envelope_direct_measure(d: Fraction, k_cap: int = 260) -> Fraction:
    if d <= 0:
        return Fraction(0, 1)
    best = Fraction(0, 1)
    for k in range(1, k_cap + 1):
        val = interval_union_measure_k(k, d)
        if val > best:
            best = val
    return best


UPPER_S_ROWS = [
    (Fraction(1, 4), Fraction(2, 7), Fraction(79, 280), Fraction(1, 20)),
    (Fraction(2, 7), Fraction(3, 10), Fraction(921, 3080), Fraction(3, 56)),
    (Fraction(3, 10), Fraction(1, 3), Fraction(67, 220), Fraction(3, 55)),
    (Fraction(1, 3), Fraction(2, 5), Fraction(23, 60), Fraction(1, 12)),
    (Fraction(2, 5), Fraction(3, 7), Fraction(59, 140), Fraction(1, 10)),
    (Fraction(3, 7), Fraction(1, 2), Fraction(37, 84), Fraction(3, 28)),
]


def envelope_piecewise_formula(d: Fraction) -> Fraction:
    if d <= 0:
        return Fraction(0, 1)
    require(d <= Fraction(1, 2), f"envelope_piecewise_formula expects d <= 1/2, got {d}")
    for e, f, knot_d, base_b in UPPER_S_ROWS:
        if e <= d <= f:
            diff = d - knot_d
            return base_b + (diff if diff > 0 else Fraction(0, 1))
    inv_floor = d.denominator // d.numerator
    for m in (inv_floor - 1, inv_floor, inv_floor + 1):
        if m >= 4 and Fraction(1, m + 1) <= d <= Fraction(1, m):
            base_b = Fraction(1, (m + 1) * (m + 2))
            knot_d = Fraction(1, m + 1) + base_b
            diff = d - knot_d
            return base_b + (diff if diff > 0 else Fraction(0, 1))
    fail(f"Could not locate SFormula interval for d={d}")
    return Fraction(0, 1)


def m_prime_exact(n: int, d: Fraction) -> Fraction:
    q = snd_nondivisor(n)
    p = least_nondivisor_prime(n)
    t_ray = d * Fraction(1, q)
    t_prime = stair_exact(p, d)
    t_env = envelope_piecewise_formula(d)
    res = t_ray
    if t_prime > res:
        res = t_prime
    if t_env > res:
        res = t_env
    return res


def gamma_main_term(c: Fraction, n: int) -> Fraction:
    require(c > 0 and n >= 1, "gamma_main_term requires c > 0 and n >= 1")
    half = Fraction(1, 2)
    one = Fraction(1, 1)
    if c <= half:
        return m_prime_exact(n, c)
    if c < one:
        return (c - half) + m_prime_exact(n, one - c)
    return c - half


def floor_frac_mul_int(c: Fraction, n: int) -> int:
    return (c.numerator * n) // c.denominator


def period_L_exact(d: Fraction, t: Fraction) -> int:
    s_d = envelope_piecewise_formula(d)
    require(t >= s_d and s_d > 0, "period_L_exact requires t >= S(d) > 0")
    inv_d_floor = d.denominator // d.numerator
    ratio = d * Fraction(s_d.denominator, s_d.numerator)
    ceil_ratio = (ratio.numerator + ratio.denominator - 1) // ratio.denominator
    q_max = max(16, 2 * inv_d_floor + 1, ceil_ratio + 2)
    lcm_val = 1
    for q in range(2, q_max + 1):
        if not is_prime_pow(q):
            continue
        w = stair_exact(q, d) if is_prime(q) else d * Fraction(1, q)
        if w > t:
            lcm_val = math.lcm(lcm_val, q)
    return lcm_val


def main() -> None:
    ast_report = self_ast_audit(os.path.abspath(__file__))
    repo_dir = "/tmp/audit_daizisheng_erdos361"
    static_report = static_audit_repo(repo_dir)

    total_checks = 0
    nc_results = {}

    # Gate 1: Dual-oracle finite equivalence (single-pass powerset brute vs bitset BnB)
    dual_oracle_pairs = 0
    for cap_n in range(1, 13):
        brute_row = oracle_powerset_brute_row(cap_n, 22)
        for target_n in range(0, 23):
            v_brute = brute_row[target_n]
            v_bnb = oracle_bitset_bnb(cap_n, target_n)
            require(
                v_brute == v_bnb,
                f"Dual-oracle mismatch at N={cap_n}, n={target_n}: brute={v_brute}, bnb={v_bnb}",
            )
            if target_n == 0:
                require(v_brute == 0, f"Expected F(N, 0) == 0, got {v_brute}")
            dual_oracle_pairs += 1
            total_checks += 1

    f_table = {}
    for cap_n in range(0, 26):
        for target_n in range(1, 27):
            f_table[(cap_n, target_n)] = oracle_bitset_bnb(cap_n, target_n)

    # Gate 2: SFormula exact rational measure verification + NC-2
    s_formula_checks = 0
    test_ds = set()
    for e, f, knot_d, _ in UPPER_S_ROWS:
        test_ds.add(e)
        test_ds.add(f)
        test_ds.add(knot_d)
        for step in range(1, 12):
            test_ds.add(e + (f - e) * Fraction(step, 12))
    for m in range(4, 16):
        e = Fraction(1, m + 1)
        f = Fraction(1, m)
        knot_d = Fraction(1, m + 1) + Fraction(1, (m + 1) * (m + 2))
        test_ds.add(e)
        test_ds.add(f)
        test_ds.add(knot_d)
        test_ds.add(e + (f - e) * Fraction(1, 3))
        test_ds.add(e + (f - e) * Fraction(3, 4))

    for d in sorted(test_ds):
        v_form = envelope_piecewise_formula(d)
        v_meas = envelope_direct_measure(d, k_cap=260)
        require(
            v_form == v_meas,
            f"SFormula mismatch at d={d}: formula={v_form}, direct_measure={v_meas}",
        )
        s_formula_checks += 1
        total_checks += 1

    s_middle_checks = 0
    for d in sorted(test_ds):
        if Fraction(1, 3) <= d <= Fraction(1, 2):
            v_form = envelope_piecewise_formula(d)
            v_mid = max(
                Fraction(1, 12),
                min(d, Fraction(2, 5)) - Fraction(3, 10),
                min(d, Fraction(3, 7)) - Fraction(9, 28),
                d - Fraction(1, 3),
            )
            require(v_form == v_mid, f"S_middle mismatch at d={d}: {v_form} != {v_mid}")
            s_middle_checks += 1
            total_checks += 1

    d_nc2 = Fraction(2, 7)
    corrupted_s_2_7 = Fraction(1, 20) + max(Fraction(0, 1), d_nc2 - Fraction(78, 280))
    true_s_2_7 = envelope_direct_measure(d_nc2, k_cap=260)
    require(corrupted_s_2_7 != true_s_2_7, "NC-2 failed to reject perturbed corner knot 78/280")
    nc_results["NC-2_perturbed_S_knot"] = {
        "status": "REJECTED_AS_EXPECTED",
        "d": str(d_nc2),
        "corrupted_value": str(corrupted_s_2_7),
        "exact_measure": str(true_s_2_7),
    }

    # Gate 3: SharpLowerBound (F_c(n) >= n * Gamma_n(c) - 2) + NC-1
    sharp_checks = 0
    min_slack_all = Fraction(100, 1)
    min_witness_all = None
    min_slack_sub1 = Fraction(100, 1)
    min_witness_sub1 = None
    nc1_minus1_violations = []
    nc1_minus3_2_sub1_violations = []

    for n in range(1, 27):
        for cap_n in range(0, 26):
            c_candidates = []
            if cap_n >= 1:
                c_candidates.append(Fraction(cap_n, n))
            c_candidates.append(Fraction(2 * cap_n + 1, 2 * n))
            c_candidates.append(Fraction(200 * cap_n + 199, 200 * n))
            for c in c_candidates:
                fl = floor_frac_mul_int(c, n)
                require(fl == cap_n, f"floor(c*n) mismatch for c={c}, n={n}")
                f_val = f_table[(fl, n)]
                g_val = gamma_main_term(c, n)
                slack = Fraction(f_val, 1) - Fraction(n, 1) * g_val
                require(
                    slack >= Fraction(-2, 1),
                    f"SharpLowerBound VIOLATED at c={c}, n={n}: F={f_val}, n*Gamma={n*g_val}, slack={slack}",
                )
                if slack < min_slack_all:
                    min_slack_all = slack
                    min_witness_all = {
                        "c": str(c),
                        "n": n,
                        "floor_cn": fl,
                        "F_c_n": f_val,
                        "n_Gamma": str(Fraction(n, 1) * g_val),
                        "slack": str(slack),
                    }
                if c < Fraction(1, 1) and slack < min_slack_sub1:
                    min_slack_sub1 = slack
                    min_witness_sub1 = {
                        "c": str(c),
                        "n": n,
                        "floor_cn": fl,
                        "F_c_n": f_val,
                        "n_Gamma": str(Fraction(n, 1) * g_val),
                        "slack": str(slack),
                    }
                if slack < Fraction(-1, 1) and len(nc1_minus1_violations) < 5:
                    nc1_minus1_violations.append(
                        {"c": str(c), "n": n, "F_c_n": f_val, "slack": str(slack)}
                    )
                if c < Fraction(1, 1) and slack < Fraction(-3, 2) and len(nc1_minus3_2_sub1_violations) < 5:
                    nc1_minus3_2_sub1_violations.append(
                        {"c": str(c), "n": n, "F_c_n": f_val, "slack": str(slack)}
                    )
                sharp_checks += 1
                total_checks += 1

    require(len(nc1_minus1_violations) > 0, "NC-1 failed to refute tightened -1 bound")
    nc_results["NC-1_tightened_sharp_lower_bound"] = {
        "status": "REJECTED_AS_EXPECTED",
        "minus_1_violation_sample": nc1_minus1_violations[0],
        "sub1_minus_3_2_violation_count": len(nc1_minus3_2_sub1_violations),
        "sub1_minus_3_2_violation_sample": (
            nc1_minus3_2_sub1_violations[0] if nc1_minus3_2_sub1_violations else None
        ),
    }

    # Gate 4: Prime staircase antitonicity (`stair_anti` / `mPrime_eq`) & reflection (`stair_reflect`) + NC-3
    primes_up_to_73 = [p for p in range(2, 74) if is_prime(p)]
    stair_checks = 0
    for k_step in range(0, 41):
        d = Fraction(k_step, 40)
        for p in primes_up_to_73:
            lhs = stair_exact(p, d)
            rhs = (d - Fraction(1, 2)) + stair_exact(p, Fraction(1, 1) - d)
            require(lhs == rhs, f"stair_reflect violated for p={p}, d={d}: {lhs} != {rhs}")
            stair_checks += 1
            total_checks += 1
        for i in range(len(primes_up_to_73)):
            for j in range(i + 1, len(primes_up_to_73)):
                p = primes_up_to_73[i]
                q = primes_up_to_73[j]
                require(
                    stair_exact(p, d) >= stair_exact(q, d),
                    f"stair_anti violated for p={p} < q={q} at d={d}",
                )
                stair_checks += 1
                total_checks += 1

    c_nc3 = Fraction(3, 4)
    bad_lhs = stair_corrupted_denom(3, c_nc3)
    bad_rhs = (c_nc3 - Fraction(1, 2)) + stair_corrupted_denom(3, Fraction(1, 1) - c_nc3)
    require(bad_lhs != bad_rhs, "NC-3a failed to reject j/p staircase reflection mismatch")
    f_16_16 = f_table[(16, 16)]
    bad_norm_pred = Fraction(16, 1) * stair_corrupted_norm(3, Fraction(1, 1))
    require(
        Fraction(f_16_16, 1) < bad_norm_pred - Fraction(2, 1),
        f"NC-3b failed to reject 1/(p-1) outer normalization at n=16, c=1: F={f_16_16}, pred={bad_norm_pred}",
    )
    nc_results["NC-3_corrupted_staircase_formula"] = {
        "status": "REJECTED_AS_EXPECTED",
        "j_over_p_reflection_lhs_vs_rhs": [str(bad_lhs), str(bad_rhs)],
        "norm_1_over_p_minus_1_F_16_16_vs_bound": [f_16_16, str(bad_norm_pred - Fraction(2, 1))],
    }

    # Gate 5: Periodicity (`period_i`), c=3/4 dichotomy, c=3/10 period 420 + NC-4
    period_checks = 0
    c_3_4 = Fraction(3, 4)
    d_1_4 = Fraction(1, 4)
    L_1_4 = period_L_exact(d_1_4, envelope_piecewise_formula(d_1_4))
    require(L_1_4 == 12, f"Expected periodL(1/4, S(1/4)) == 12, got {L_1_4}")

    seq_3_4 = [gamma_main_term(c_3_4, n) for n in range(1, 121)]
    for n in range(1, 97):
        require(
            seq_3_4[n - 1] == seq_3_4[n + 12 - 1],
            f"c=3/4 failed period 12 at n={n}",
        )
        if n % 6 == 0:
            expected = Fraction(3, 10) if (n % 4 == 0) else Fraction(5, 16)
            require(
                seq_3_4[n - 1] == expected,
                f"c=3/4 dichotomy failed at n={n}: got {seq_3_4[n-1]}, expected {expected}",
            )
        period_checks += 1
        total_checks += 1

    c_3_10 = Fraction(3, 10)
    L_3_10 = period_L_exact(c_3_10, envelope_piecewise_formula(c_3_10))
    require(L_3_10 == 420, f"Expected periodL(3/10, S(3/10)) == 420, got {L_3_10}")

    seq_3_10 = [gamma_main_term(c_3_10, n) for n in range(1, 841)]
    dist_3_10 = {}
    for n in range(1, 421):
        require(
            seq_3_10[n - 1] == seq_3_10[n + 420 - 1],
            f"c=3/10 failed period 420 at n={n}",
        )
        key = str(seq_3_10[n - 1])
        dist_3_10[key] = dist_3_10.get(key, 0) + 1
        period_checks += 1
        total_checks += 1

    proper_divs_12 = [1, 2, 3, 4, 6]
    for t_div in proper_divs_12:
        is_per = all(seq_3_4[n - 1] == seq_3_4[n + t_div - 1] for n in range(1, 37))
        require(not is_per, f"NC-4 failed: proper divisor {t_div} acted as period for c=3/4")
        total_checks += 1

    proper_divs_420 = [d for d in range(1, 420) if 420 % d == 0]
    for t_div in proper_divs_420:
        is_per = all(seq_3_10[n - 1] == seq_3_10[n + t_div - 1] for n in range(1, 421))
        require(not is_per, f"NC-4 failed: proper divisor {t_div} acted as period for c=3/10")
        total_checks += 1

    nc_results["NC-4_subperiod_minimality"] = {
        "status": "REJECTED_AS_EXPECTED",
        "c_3_4_rejected_proper_divisors": proper_divs_12,
        "c_3_10_rejected_proper_divisor_count": len(proper_divs_420),
    }

    # Gate 6: Regular range c >= 1 exact identity F(M, n) == M - ceil(n/2) + NC-5
    regular_checks = 0
    for cap_m in range(1, 26):
        for n in range(1, cap_m + 1):
            exact_f = f_table[(cap_m, n)]
            ceil_half = (n + 1) // 2
            require(
                exact_f == cap_m - ceil_half,
                f"Regular range F(M,n) != M - ceil(n/2) at M={cap_m}, n={n}: got {exact_f}",
            )
            regular_checks += 1
            total_checks += 1

    nc5_f = f_table[(5, 3)]
    nc5_wrong = 5 - (3 // 2)
    require(nc5_f != nc5_wrong, "NC-5 failed to reject M - floor(n/2) at (M=5, n=3)")
    nc_results["NC-5_regular_range_floor_decoy"] = {
        "status": "REJECTED_AS_EXPECTED",
        "M": 5,
        "n": 3,
        "exact_F": nc5_f,
        "wrong_floor_formula": nc5_wrong,
    }

    sample_3_4 = []
    for n in (6, 12, 18, 24):
        fl = floor_frac_mul_int(c_3_4, n)
        fn = f_table[(fl, n)]
        gn = gamma_main_term(c_3_4, n)
        sample_3_4.append(
            {
                "n": n,
                "floor_cn": fl,
                "F_c_n": fn,
                "n_Gamma": str(Fraction(n, 1) * gn),
                "Gamma_n": str(gn),
                "F_minus_nGamma": str(Fraction(fn, 1) - Fraction(n, 1) * gn),
            }
        )

    summary = {
        "status": "ALL_GATES_PASSED",
        "ast_self_audit": ast_report,
        "static_repo_audit": static_report,
        "total_exact_checks": total_checks,
        "gate_counts": {
            "G1_dual_oracle_powerset_vs_bnb": dual_oracle_pairs,
            "G2_SFormula_and_Smiddle_measure": s_formula_checks + s_middle_checks,
            "G3_SharpLowerBound_exact_grid_and_near_jump": sharp_checks,
            "G4_prime_stair_antitonicity_and_reflection": stair_checks,
            "G5_periodicity_12_and_420_plus_minimality": (
                period_checks + len(proper_divs_12) + len(proper_divs_420)
            ),
            "G6_regular_range_c_ge_1": regular_checks,
        },
        "sharp_lower_bound_extremals": {
            "min_slack_overall": min_witness_all,
            "min_slack_0_lt_c_lt_1": min_witness_sub1,
        },
        "period_distributions": {
            "c_3_4_period_12_values": [str(x) for x in seq_3_4[:12]],
            "c_3_10_period_420_value_counts": dist_3_10,
        },
        "c_3_4_multiples_of_6_finite_samples": sample_3_4,
        "negative_controls": nc_results,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
