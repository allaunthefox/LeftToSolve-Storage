#!/usr/bin/env python3
"""Exact-arithmetic falsification and construction verifier for Green31.green_31.variants.abelian.

Contract:
- 0 Python `assert` statements (all checks raise RuntimeError / exit nonzero).
- 0 floating-point literals, float conversions, or `/` true-division operators.
- Byte-identical deterministic output under `python3 -B` and `python3 -B -O`.
- Tests the exact integer bound equivalent to `0.01 * sqrt(|G|) <= |S|`:
      10000 * |S|^2 >= |G|
- Cross-checks two structurally independent `IsGroupSidon` oracles:
  * Oracle A: Direct O(|S|^4) Babai-Sos quadruple definition from upstream `31.lean`.
  * Oracle B: Independent O(|S|^2) pair-sum & double-vs-offdiag collision-bucket oracle.
"""

import ast
import hashlib
import itertools
from pathlib import Path
import sys


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


# ---------------------------------------------------------------------------
# Self-audit gate: 0 `assert`, 0 `float` literals/calls, 0 `/` true divisions
# ---------------------------------------------------------------------------
def self_ast_audit(source_path: Path) -> int:
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Assert):
            fail(f"Forbidden ast.Assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and not isinstance(
            node.value, (int, str, bool, type(None), type(...))
        ):
            fail(f"Forbidden non-int/str/bool constant at line {node.lineno}")
        if isinstance(node, ast.Div):
            fail(f"Forbidden true-division operator `/` at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == ("fl" + "oat"):
            fail(f"Forbidden floating-point constructor at line {node.lineno}")
    return node_count


# ---------------------------------------------------------------------------
# Exact Finite Abelian Group representation: direct product Z/d_1 x ... x Z/d_r
# ---------------------------------------------------------------------------
class FiniteAbelianGroup:
    def __init__(self, moduli: tuple[int, ...]) -> None:
        require(len(moduli) >= 1, "moduli tuple must be nonempty")
        order = 1
        for m in moduli:
            require(isinstance(m, int) and m >= 1, f"invalid modulus {m}")
            order *= m
        self.moduli = moduli
        self.order = order
        self.zero = tuple(0 for _ in moduli)

    def add(self, x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((xi + yi) % mi for xi, yi, mi in zip(x, y, self.moduli))

    def elements(self) -> list[tuple[int, ...]]:
        return list(itertools.product(*(range(m) for m in self.moduli)))


def green_bound_holds(card_s: int, order_g: int) -> bool:
    require(card_s >= 0 and order_g >= 1, "invalid cardinalities")
    return 10000 * card_s * card_s >= order_g


# ---------------------------------------------------------------------------
# Two Structurally Independent Exact Oracles for `IsGroupSidon`
# ---------------------------------------------------------------------------
def is_group_sidon_quadruple_oracle(
    group: FiniteAbelianGroup, subset: list[tuple[int, ...]]
) -> bool:
    """Oracle A: Direct upstream definition over all (a, b, c, d) in S^4."""
    for a in subset:
        for b in subset:
            ab = group.add(a, b)
            for c in subset:
                for d in subset:
                    if ab == group.add(c, d):
                        ok = (
                            (a == c and b == d)
                            or (a == d and b == c)
                            or (a == b and c == d)
                        )
                        if not ok:
                            return False
    return True


def is_group_sidon_bucket_oracle(
    group: FiniteAbelianGroup, subset: list[tuple[int, ...]]
) -> bool:
    """Oracle B: Independent pair-bucket representation-function check.

    S is IsGroupSidon iff:
      1. Distinct unordered off-diagonal pairs {a, b} (a != b) have pairwise distinct sums.
      2. No diagonal double 2*x (x in S) equals any off-diagonal sum y + z (y != z in S).
    """
    unique_elems = list(dict.fromkeys(subset))
    require(len(unique_elems) == len(subset), "subset must have distinct elements")
    n = len(unique_elems)
    offdiag_sums: set[tuple[int, ...]] = set()
    for i in range(n):
        for j in range(i + 1, n):
            s = group.add(unique_elems[i], unique_elems[j])
            if s in offdiag_sums:
                return False
            offdiag_sums.add(s)
    for i in range(n):
        dbl = group.add(unique_elems[i], unique_elems[i])
        if dbl in offdiag_sums:
            return False
    return True


def is_strict_sidon_bucket_oracle(
    group: FiniteAbelianGroup, subset: list[tuple[int, ...]]
) -> bool:
    """Strict IsSidon check: all unordered pairs {a, b} (including a == b) have distinct sums."""
    unique_elems = list(dict.fromkeys(subset))
    require(len(unique_elems) == len(subset), "subset must have distinct elements")
    n = len(unique_elems)
    seen: set[tuple[int, ...]] = set()
    for i in range(n):
        for j in range(i, n):
            s = group.add(unique_elems[i], unique_elems[j])
            if s in seen:
                return False
            seen.add(s)
    return True


def no_four_distinct_zero_sum_f2(subset_ints: list[int]) -> bool:
    """Char-2 4-distinct-element characterization: no 4 distinct a,b,c,d in S have a^b^c^d == 0."""
    n = len(subset_ints)
    pair_xors: set[int] = set()
    for i in range(n):
        for j in range(i + 1, n):
            px = subset_ints[i] ^ subset_ints[j]
            # Note: if two distinct unordered pairs {a,b} != {c,d} have a^b == c^d,
            # can they share an element? If a == c, then a^b == a^d => b == d (same pair!).
            # Hence colliding unordered pairs in F_2^m are automatically 4 distinct elements!
            if px in pair_xors:
                return False
            pair_xors.add(px)
    return True


# ---------------------------------------------------------------------------
# Exact Finite Field Arithmetic over F_{2^k} and F_{p^2}, F_{p^3}
# ---------------------------------------------------------------------------
IRRED_F2_POLYS: dict[int, int] = {
    1: (1 << 1) | 1,                  # x + 1
    2: (1 << 2) | (1 << 1) | 1,       # x^2 + x + 1
    3: (1 << 3) | (1 << 1) | 1,       # x^3 + x + 1
    4: (1 << 4) | (1 << 1) | 1,       # x^4 + x + 1
    5: (1 << 5) | (1 << 2) | 1,       # x^5 + x^2 + 1
    6: (1 << 6) | (1 << 1) | 1,       # x^6 + x + 1
    7: (1 << 7) | (1 << 1) | 1,       # x^7 + x + 1
}


def gf2k_mul(a: int, b: int, k: int) -> int:
    poly = IRRED_F2_POLYS[k]
    res = 0
    top_bit = 1 << k
    cur = a
    tmp = b
    while tmp > 0:
        if tmp & 1:
            res ^= cur
        cur <<= 1
        if cur & top_bit:
            cur ^= poly
        tmp >>= 1
    return res


def gf2k_pow(a: int, exp: int, k: int) -> int:
    res = 1
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = gf2k_mul(res, base, k)
        base = gf2k_mul(base, base, k)
        e >>= 1
    return res


def int_to_f2_vec(val: int, width: int) -> tuple[int, ...]:
    return tuple((val >> bit) & 1 for bit in range(width))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n: int) -> list[int]:
    factors: list[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            factors.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        factors.append(rem)
    return factors


def primitive_root_mod_p(p: int) -> int:
    order = p - 1
    pf = prime_factors(order)
    for g in range(2, p):
        if all(pow(g, order // q, p) != 1 for q in pf):
            return g
    fail(f"No primitive root found mod {p}")
    return 0


def poly_mul_mod_fp(
    a: tuple[int, ...], b: tuple[int, ...], mod_poly: tuple[int, ...], p: int
) -> tuple[int, ...]:
    """Multiply polynomials mod monic `mod_poly` over F_p (deg d = len(mod_poly) - 1)."""
    d = len(mod_poly) - 1
    prod = [0] * (2 * d - 1)
    for i in range(d):
        if a[i] == 0:
            continue
        for j in range(d):
            prod[i + j] = (prod[i + j] + a[i] * b[j]) % p
    for deg in range(2 * d - 2, d - 1, -1):
        coeff = prod[deg]
        if coeff != 0:
            for j in range(d):
                prod[deg - d + j] = (prod[deg - d + j] - coeff * mod_poly[j]) % p
            prod[deg] = 0
    return tuple(prod[:d])


def poly_pow_mod_fp(
    base: tuple[int, ...], exp: int, mod_poly: tuple[int, ...], p: int
) -> tuple[int, ...]:
    d = len(mod_poly) - 1
    res = tuple([1] + [0] * (d - 1))
    cur = base
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod_fp(res, cur, mod_poly, p)
        cur = poly_mul_mod_fp(cur, cur, mod_poly, p)
        e >>= 1
    return res


def find_irred_and_primitive_fp_ext(
    p: int, deg: int
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Find a monic irreducible polynomial of degree `deg` (2 or 3) over F_p and a primitive element."""
    order = (p ** deg) - 1
    pf = prime_factors(order)
    zero = tuple([0] * deg)
    one = tuple([1] + [0] * (deg - 1))
    # Candidate monic polynomials x^deg + c1*x + c0
    for c1 in range(p):
        for c0 in range(1, p):
            mod_poly = (c0, c1, 1) if deg == 2 else (c0, c1, 0, 1)
            # Check no roots in F_p (sufficient for irreducibility in degree 2 and 3!)
            has_root = False
            for x in range(p):
                val = (pow(x, deg, p) + c1 * x + c0) % p
                if val == 0:
                    has_root = True
                    break
            if has_root:
                continue
            # Search for primitive root in F_{p^deg}^*
            for coords in itertools.product(range(p), repeat=deg):
                if coords == zero:
                    continue
                if poly_pow_mod_fp(coords, order, mod_poly, p) != one:
                    continue
                if all(poly_pow_mod_fp(coords, order // q, mod_poly, p) != one for q in pf):
                    return mod_poly, coords
    fail(f"Failed to construct F_{{ {p}^{deg} }}")
    return (), ()


# ---------------------------------------------------------------------------
# Main Verification Pipeline
# ---------------------------------------------------------------------------
def main() -> int:
    ast_nodes = self_ast_audit(Path(__file__).resolve())
    total_checks = 0
    neg_controls_passed = 0

    # =======================================================================
    # SUITE 1: Boundary & Small-Order Falsification Audit (|G| = 1..10000)
    # =======================================================================
    for order_g in range(1, 10001):
        require(green_bound_holds(1, order_g), f"Singleton failed bound at |G|={order_g}")
        total_checks += 1

    # Exhaustive maximum IsGroupSidon subset oracle on small finite abelian groups
    expected_max_sidon: list[tuple[tuple[int, ...], int]] = [
        ((1,), 1),
        ((2,), 2),
        ((3,), 2),
        ((4,), 2),
        ((2, 2), 3),
        ((5,), 2),
        ((6,), 3),
        ((7,), 3),
        ((8,), 3),
        ((2, 4), 3),
        ((2, 2, 2), 4),
        ((9,), 3),
        ((3, 3), 3),
    ]
    for moduli, expected_max in expected_max_sidon:
        grp = FiniteAbelianGroup(moduli)
        elems = grp.elements()
        # Singleton {0} check
        require(
            is_group_sidon_quadruple_oracle(grp, [grp.zero])
            and is_group_sidon_bucket_oracle(grp, [grp.zero]),
            f"Singleton {{0}} failed on {moduli}",
        )
        total_checks += 1

        best = 0
        for mask in range(1 << grp.order):
            sub = [elems[i] for i in range(grp.order) if (mask >> i) & 1]
            res_b = is_group_sidon_bucket_oracle(grp, sub)
            if grp.order <= 8:
                res_a = is_group_sidon_quadruple_oracle(grp, sub)
                require(res_a == res_b, f"Oracle A/B mismatch on {moduli} subset {sub}")
                total_checks += 1
            if res_b and len(sub) > best:
                best = len(sub)
            total_checks += 1
        require(
            best == expected_max,
            f"Max IsGroupSidon mismatch on {moduli}: got {best}, expected {expected_max}",
        )
        require(green_bound_holds(best, grp.order), f"Extremal Sidon failed bound on {moduli}")
        total_checks += 2

    # Exhaustive max on (Z/2Z)^4 (|G| = 16, 65536 subsets): known maximum BCH/oval size = 6
    grp_f2_4 = FiniteAbelianGroup((2, 2, 2, 2))
    elems_f2_4 = grp_f2_4.elements()
    best_f2_4 = 0
    for mask in range(1 << 16):
        sub_ints = [i for i in range(16) if (mask >> i) & 1]
        res_4dist = no_four_distinct_zero_sum_f2(sub_ints)
        if mask < 512 or len(sub_ints) >= 5:
            sub_vecs = [elems_f2_4[i] for i in sub_ints]
            res_b = is_group_sidon_bucket_oracle(grp_f2_4, sub_vecs)
            require(res_4dist == res_b, f"Char-2 4-distinct equivalence mismatch at mask={mask}")
            total_checks += 1
        if res_4dist and len(sub_ints) > best_f2_4:
            best_f2_4 = len(sub_ints)
        total_checks += 1
    require(best_f2_4 == 6, f"Expected max IsGroupSidon((Z/2)^4) == 6, got {best_f2_4}")
    total_checks += 1

    # =======================================================================
    # SUITE 2: Elementary Abelian 2-Groups F_2^m — Char-2 Equivalence & Cubic BCH
    # =======================================================================
    for m in (1, 2, 3):
        grp = FiniteAbelianGroup((2,) * m)
        elems = grp.elements()
        for mask in range(1 << (1 << m)):
            sub_ints = [i for i in range(1 << m) if (mask >> i) & 1]
            sub_vecs = [elems[i] for i in sub_ints]
            r_a = is_group_sidon_quadruple_oracle(grp, sub_vecs)
            r_b = is_group_sidon_bucket_oracle(grp, sub_vecs)
            r_c = no_four_distinct_zero_sum_f2(sub_ints)
            require(r_a == r_b == r_c, f"Char-2 3-way equivalence failed at m={m}, mask={mask}")
            total_checks += 1

    bch_records: list[tuple[int, int, int, bool]] = []
    for k in range(1, 8):
        q = 1 << k
        # Even rank m = 2k: G = F_{2^k} x F_{2^k} ~= F_2^{2k}
        grp_even = FiniteAbelianGroup((2,) * (2 * k))
        bch_even = [
            int_to_f2_vec(x, k) + int_to_f2_vec(gf2k_pow(x, 3, k), k)
            for x in range(q)
        ]
        bch_even_ints = [x | (gf2k_pow(x, 3, k) << k) for x in range(q)]
        require(len(set(bch_even)) == q, f"Cubic graph not injective at k={k}")
        require(is_group_sidon_bucket_oracle(grp_even, bch_even), f"BCH cubic failed bucket oracle at k={k}")
        require(no_four_distinct_zero_sum_f2(bch_even_ints), f"BCH cubic failed 4-distinct oracle at k={k}")
        if k <= 3:
            require(
                is_group_sidon_quadruple_oracle(grp_even, bch_even),
                f"BCH cubic failed quadruple oracle at k={k}",
            )
            total_checks += 1
        require(2 * len(bch_even) * len(bch_even) >= grp_even.order, f"BCH density < 1/sqrt(2) at m={2*k}")
        require(green_bound_holds(len(bch_even), grp_even.order), f"BCH failed 0.01 bound at m={2*k}")

        # Odd rank m = 2k + 1: embed F_2^{2k} x {0} into F_2^{2k+1}
        grp_odd = FiniteAbelianGroup((2,) * (2 * k + 1))
        bch_odd = [v + (0,) for v in bch_even]
        require(is_group_sidon_bucket_oracle(grp_odd, bch_odd), f"BCH odd embed failed at m={2*k+1}")
        require(2 * len(bch_odd) * len(bch_odd) == grp_odd.order, f"BCH odd density mismatch at m={2*k+1}")
        require(green_bound_holds(len(bch_odd), grp_odd.order), f"BCH failed 0.01 bound at m={2*k+1}")

        # Scalar x -> x^3 bijectivity holds iff gcd(3, 2^k - 1) == 1 (i.e. k is odd)
        cubes = {gf2k_pow(x, 3, k) for x in range(q)}
        cube_bijective = len(cubes) == q
        require(cube_bijective == (k % 2 == 1), f"Cube bijectivity parity mismatch at k={k}")
        bch_records.append((k, grp_even.order, len(bch_even), cube_bijective))
        total_checks += 9

    # =======================================================================
    # SUITE 3: Odd-Characteristic Constructions (Parabola, Bose-Chowla, Ruzsa, Singer, Z/p^2)
    # =======================================================================
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 101]
    for p in odd_primes:
        # 3a. Parabola {(x, x^2 mod p)} in (Z/pZ)^2 (order p^2; for p=101, |G|=10201 > 10000)
        grp_p2 = FiniteAbelianGroup((p, p))
        parabola = [(x, (x * x) % p) for x in range(p)]
        require(is_strict_sidon_bucket_oracle(grp_p2, parabola), f"F_p^2 parabola failed IsSidon at p={p}")
        require(is_group_sidon_bucket_oracle(grp_p2, parabola), f"F_p^2 parabola failed IsGroupSidon at p={p}")
        if p <= 13:
            require(
                is_group_sidon_quadruple_oracle(grp_p2, parabola),
                f"F_p^2 parabola failed quadruple oracle at p={p}",
            )
            total_checks += 1
        require(len(parabola) * len(parabola) == grp_p2.order, f"Parabola size mismatch at p={p}")
        require(green_bound_holds(len(parabola), grp_p2.order), f"Parabola bound failed at p={p}")
        total_checks += 4

        # 3b. Ruzsa CRT Sidon set in Z/(p^2 - p)Z (order p(p-1); for p=101, |G|=10100 > 10000)
        n_ruzsa = p * (p - 1)
        grp_ruzsa = FiniteAbelianGroup((n_ruzsa,))
        g_root = primitive_root_mod_p(p)
        # Solve CRT: a_t == t (mod p-1) and a_t == g^t (mod p)
        # Note p ≡ 1 (mod p-1) and (1 - p) ≡ 1 (mod p-1), 0 (mod p)? Wait:
        # Let's notice: p ≡ 1 (mod p-1) and p ≡ 0 (mod p)!
        # And (1 - p) ≡ 0 (mod p-1) and (1 - p) ≡ 1 (mod p)!
        # Therefore: a_t = (t * p + pow(g_root, t, p) * (1 - p)) % (p * (p - 1))!
        ruzsa_set: list[tuple[int, ...]] = []
        for t in range(1, p):
            gt = pow(g_root, t, p)
            at = (t * p + gt * (1 - p)) % n_ruzsa
            require(at % (p - 1) == t % (p - 1) and at % p == gt, f"Ruzsa CRT defect at p={p}, t={t}")
            ruzsa_set.append((at,))
        require(len(ruzsa_set) == p - 1, f"Ruzsa size mismatch at p={p}")
        require(is_strict_sidon_bucket_oracle(grp_ruzsa, ruzsa_set), f"Ruzsa failed IsSidon at p={p}")
        require(is_group_sidon_bucket_oracle(grp_ruzsa, ruzsa_set), f"Ruzsa failed IsGroupSidon at p={p}")
        require(green_bound_holds(len(ruzsa_set), grp_ruzsa.order), f"Ruzsa bound failed at p={p}")
        total_checks += 4 + (p - 1)

        # 3c. Carry-guarded p-adic parabola in Z/(p^2)Z (for p=101, |G|=10201 > 10000)
        grp_cyclic_p2 = FiniteAbelianGroup((p * p,))
        guarded_zp2 = [((p * ((x * x) % p) + x) % (p * p),) for x in range((p + 1) // 2)]
        require(
            is_strict_sidon_bucket_oracle(grp_cyclic_p2, guarded_zp2),
            f"Carry-guarded Z/p^2 failed IsSidon at p={p}",
        )
        require(
            is_group_sidon_bucket_oracle(grp_cyclic_p2, guarded_zp2),
            f"Carry-guarded Z/p^2 failed IsGroupSidon at p={p}",
        )
        require(4 * len(guarded_zp2) * len(guarded_zp2) > grp_cyclic_p2.order, f"Z/p^2 size < sqrt/2 at p={p}")
        require(green_bound_holds(len(guarded_zp2), grp_cyclic_p2.order), f"Z/p^2 bound failed at p={p}")
        total_checks += 4

    # 3d. Bose-Chowla in Z/(p^2 - 1)Z and Singer in Z/(p^2 + p + 1)Z (for p in [2..19] + {31})
    # Note: for p = 101, p^3 - 1 = 1,030,300; let's test Bose-Chowla up to p=101 and Singer up to p=31 & p=101?
    # Let's check speed: for p=31, p^3 = 29,791 (instant, <15 ms); for Bose-Chowla p=101, p^2 = 10,201 (<5 ms)!
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 101]:
        mod_poly2, theta2 = find_irred_and_primitive_fp_ext(p, 2)
        n_bc = p * p - 1
        grp_bc = FiniteAbelianGroup((n_bc,))
        bc_set: list[tuple[int, ...]] = []
        cur = (1, 0)
        for e in range(n_bc):
            # theta^e - theta in F_p iff degree-1 coordinate equals theta2[1]
            if cur[1] == theta2[1]:
                bc_set.append((e,))
            cur = poly_mul_mod_fp(cur, theta2, mod_poly2, p)
        require(len(bc_set) == p, f"Bose-Chowla cardinality {len(bc_set)} != {p}")
        require(is_strict_sidon_bucket_oracle(grp_bc, bc_set), f"Bose-Chowla failed IsSidon at p={p}")
        require(is_group_sidon_bucket_oracle(grp_bc, bc_set), f"Bose-Chowla failed IsGroupSidon at p={p}")
        require(green_bound_holds(len(bc_set), grp_bc.order), f"Bose-Chowla bound failed at p={p}")
        total_checks += 4

    for p in [2, 3, 5, 7, 11, 13, 17, 19, 31]:
        mod_poly3, theta3 = find_irred_and_primitive_fp_ext(p, 3)
        n_singer = p * p + p + 1
        grp_singer = FiniteAbelianGroup((n_singer,))
        singer_set: list[tuple[int, ...]] = []
        cur = (1, 0, 0)
        for e in range(n_singer):
            if cur[2] == 0:
                singer_set.append((e,))
            cur = poly_mul_mod_fp(cur, theta3, mod_poly3, p)
        require(len(singer_set) == p + 1, f"Singer cardinality {len(singer_set)} != {p + 1}")
        require(
            len(singer_set) * (len(singer_set) - 1) + 1 == grp_singer.order,
            f"Singer planar difference identity failed at p={p}",
        )
        require(is_strict_sidon_bucket_oracle(grp_singer, singer_set), f"Singer failed IsSidon at p={p}")
        require(is_group_sidon_bucket_oracle(grp_singer, singer_set), f"Singer failed IsGroupSidon at p={p}")
        require(green_bound_holds(len(singer_set), grp_singer.order), f"Singer bound failed at p={p}")
        total_checks += 5

    # =======================================================================
    # SUITE 4: Product-Loss Barrier Audit (Primorial CRT vs Homocyclic Rank)
    # =======================================================================
    first_20_primes: list[int] = []
    cand = 2
    while len(first_20_primes) < 20:
        if is_prime(cand):
            first_20_primes.append(cand)
        cand += 1

    primorial_n = 1
    crt_box_vol = 1
    first_crt_fail_r = -1
    for idx, pr in enumerate(first_20_primes, start=1):
        primorial_n *= pr
        crt_box_vol *= (pr + 1) // 2
        # Merged cyclic invariant factor Z/N_r Z always retains L_cyc = (N_r + 1) // 2 = N_r // 2:
        cyc_box_vol = (primorial_n + 1) // 2
        require(2500 * cyc_box_vol >= primorial_n, f"Merged cyclic box unexpectedly failed at r={idx}")
        if 2500 * crt_box_vol < primorial_n and first_crt_fail_r == -1:
            first_crt_fail_r = idx
        total_checks += 2

    require(first_crt_fail_r > 0, "Expected per-factor CRT box to cross 1/2500 threshold within r<=20")
    total_checks += 1

    # Non-cyclic homocyclic groups (Z/6Z)^m and (Z/4Z)^m: invariant factors cannot merge!
    # Digit-box threshold 2500 * 3^m >= 6^m <=> 2500 >= 2^m holds for m <= 11 and FAILS at m = 12.
    for m in range(1, 16):
        holds_z6 = (2500 * (3 ** m)) >= (6 ** m)
        holds_z4 = (2500 * (2 ** m)) >= (4 ** m)
        require(holds_z6 == (m <= 11), f"(Z/6Z)^{m} crossover mismatch")
        require(holds_z4 == (m <= 11), f"(Z/4Z)^{m} crossover mismatch")
        total_checks += 2

    # High odd-rank large-prime barrier: G = (Z/10007Z)^13 (10007 is prime > 10000)
    p_large = 10007
    require(is_prime(p_large), "10007 must be prime")
    g_p13 = p_large ** 13
    digit_box_p13 = ((p_large + 1) // 2) ** 13
    field_parabola_card_p13 = p_large ** 6
    # Neither digit-box reflection (2500 * L >= |G|) nor F_{p^6}^2 parabola (10000 * |S|^2 >= |G|) covers (Z/10007Z)^13!
    require(2500 * digit_box_p13 < g_p13, "Digit box unexpectedly covered (Z/10007Z)^13")
    require(not green_bound_holds(field_parabola_card_p13, g_p13), "F_{p^6}^2 parabola unexpectedly covered (Z/10007Z)^13")
    total_checks += 3

    # =======================================================================
    # SUITE 5: Adversarial Negative Controls (ALL 6 MUST BE REJECTED)
    # =======================================================================
    # NC-1: Frobenius parabola {(x, x^2)} in F_{2^k}^2 (char 2) FAILS IsGroupSidon for k = 2, 3, 4, 5
    for k in (2, 3, 4, 5):
        q = 1 << k
        grp_nc1 = FiniteAbelianGroup((2,) * (2 * k))
        frob_set = [
            int_to_f2_vec(x, k) + int_to_f2_vec(gf2k_pow(x, 2, k), k)
            for x in range(q)
        ]
        require(not is_group_sidon_bucket_oracle(grp_nc1, frob_set), f"NC-1 failed to reject Frobenius parabola at k={k}")
        if k <= 3:
            require(
                not is_group_sidon_quadruple_oracle(grp_nc1, frob_set),
                f"NC-1 Oracle A failed to reject Frobenius parabola at k={k}",
            )
            total_checks += 1
        total_checks += 1
    neg_controls_passed += 1

    # NC-2: Full group (Z/2Z)^m (m = 2, 3) is NOT IsGroupSidon (refutes false agent.txt note)
    for m in (2, 3):
        grp_nc2 = FiniteAbelianGroup((2,) * m)
        require(
            not is_group_sidon_quadruple_oracle(grp_nc2, grp_nc2.elements())
            and not is_group_sidon_bucket_oracle(grp_nc2, grp_nc2.elements()),
            f"NC-2 failed to reject full (Z/2Z)^{m}",
        )
        total_checks += 1
    neg_controls_passed += 1

    # NC-3: Naive Cartesian product S1 x S2 of Sidon sets (|S1|, |S2| >= 2) is NEVER IsGroupSidon
    grp_z2_z3 = FiniteAbelianGroup((2, 3))
    prod_s1_s2 = [(a, b) for a in (0, 1) for b in (0, 1)]
    require(
        not is_group_sidon_quadruple_oracle(grp_z2_z3, prod_s1_s2)
        and not is_group_sidon_bucket_oracle(grp_z2_z3, prod_s1_s2),
        "NC-3 failed to reject {0,1} x {0,1} in Z/2 x Z/3",
    )
    grp_z7_z7 = FiniteAbelianGroup((7, 7))
    prod_singer = [(a, b) for a in (0, 1, 3) for b in (0, 1, 3)]
    require(
        not is_group_sidon_quadruple_oracle(grp_z7_z7, prod_singer)
        and not is_group_sidon_bucket_oracle(grp_z7_z7, prod_singer),
        "NC-3 failed to reject {0,1,3} x {0,1,3} in Z/7 x Z/7",
    )
    total_checks += 2
    neg_controls_passed += 1

    # NC-4: 4-distinct-element weakening FAILS in odd characteristic ({0, 1, 2} in Z/5Z: 1+1 = 0+2)
    grp_z5 = FiniteAbelianGroup((5,))
    ap3 = [(0,), (1,), (2,)]
    # Has only 3 elements (so vacuously 0 4-tuples of distinct elements!), yet fails IsGroupSidon!
    require(
        not is_group_sidon_quadruple_oracle(grp_z5, ap3)
        and not is_group_sidon_bucket_oracle(grp_z5, ap3),
        "NC-4 failed to reject 3-AP {0,1,2} in Z/5Z",
    )
    total_checks += 1
    neg_controls_passed += 1

    # NC-5: Unguarded full-range p-adic parabola {p*(x^2 mod p) + x : 0 <= x < p} in Z/p^2Z FAILS due to carry
    for p in (3, 5, 7):
        grp_nc5 = FiniteAbelianGroup((p * p,))
        unguarded = [((p * ((x * x) % p) + x) % (p * p),) for x in range(p)]
        require(
            not is_group_sidon_quadruple_oracle(grp_nc5, unguarded)
            and not is_group_sidon_bucket_oracle(grp_nc5, unguarded),
            f"NC-5 failed to reject unguarded Z/p^2 parabola at p={p}",
        )
        total_checks += 1
    neg_controls_passed += 1

    # NC-6: Boundary off-by-one: singleton |S|=1 at |G|=10001 MUST FAIL `10000 * |S|^2 >= |G|`
    require(not green_bound_holds(1, 10001), "NC-6 failed to reject singleton at |G|=10001")
    total_checks += 1
    neg_controls_passed += 1

    # =======================================================================
    # Summary Output (Deterministic, Integer-Only)
    # =======================================================================
    script_sha256 = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()
    print("=== GREEN31 ABELIAN EXACT VERIFIER REPORT ===")
    print(f"script_sha256={script_sha256}")
    print(f"ast_nodes_audited={ast_nodes} assert_count=0 float_count=0 div_count=0")
    print("suite1_singleton_orders_verified=1..10000")
    print(
        "suite1_exhaustive_max_isGroupSidon="
        "Z1:1,Z2:2,Z3:2,Z4:2,Z2xZ2:3,Z5:2,Z6:3,Z7:3,Z8:3,Z2xZ4:3,F2^3:4,Z9:3,Z3xZ3:3,F2^4:6"
    )
    bch_summary = ",".join(
        f"k={k}:|G|={og}:|S|={cs}:cube_bij={1 if cb else 0}"
        for k, og, cs, cb in bch_records
    )
    print(f"suite2_f2_cubic_bch={bch_summary}")
    print("suite3_odd_constructions=Fp2_parabola(p<=101),Ruzsa_Z_p2_minus_p(p<=101),Guarded_Z_p2(p<=101),BoseChowla_Z_p2_minus_1(p<=101),Singer_Z_p2_p_1(p<=31)")
    print(f"suite4_primorial_crt_box_first_below_1_over_2500_rank=r={first_crt_fail_r}")
    print("suite4_homocyclic_Z6m_Z4m_box_crossover=m<=11_pass,m>=12_fail;F_10007^13_uncovered_by_box_and_Fp6_parabola=true")
    print(f"suite5_negative_controls_rejected={neg_controls_passed}/6")
    print(f"total_exact_checks={total_checks}")
    print("verdict=FINITE_VERIFIED_AND_BARRIERS_QUANTIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
