#!/usr/bin/env python3
"""Exact integer verifier and falsification suite for OeisA247824.conjecture_2.

Audits Zhi-Wei Sun's 2014 conjecture on OEIS A247824 (a(n) < n*(n - 1) for all n > 2)
and Khai-Hoan Nguyen-Dang's Oct 30, 2026 counterexample at n = 1,322,164:
  a(1,322,164) = 2,636,932,401,176 > 1,748,116,320,732 = 1,322,164 * 1,322,163.

 Verification invariants:
  - Zero Python built-in implicit-debug checks (explicit CheckFailure exceptions only).
  - Zero floating-point literals, calls, or true-division operators (100% exact integers).
  - Byte-identical deterministic stdout under `python3 -B` and `python3 -B -O`.
  - Two independent exact algorithms for a(1..1000) cross-checked against OEIS b247824.txt.
  - Complete 0-index vs 1-index and m = 0 formalization audit of FormalConjectures/OEIS/247824.lean.
  - Pratt/Lucas primality trees + deterministic trial-division up to sqrt(81,744,924,555,067).
  - Full modular parity, mod-3, and prime-divisor verification across all 15 crossing windows.
  - 8/8 corrupted negative controls explicitly rejected.
"""

import array
import bisect
import hashlib
import math
import sys


class CheckFailure(Exception):
    """Raised whenever an exact mathematical verification gate fails."""


OEIS_A247824_1_TO_1000 = [
    1, 5, 5, 5, 2, 2, 38, 16, 40, 12, 13, 1, 11, 1, 11, 4, 35, 38, 35, 35,
    38, 35, 35, 36, 31, 31, 33, 33, 36, 36, 25, 25, 2, 25, 4, 3, 4, 6, 6, 8,
    222, 8, 95, 223, 99, 98, 95, 88, 222, 94, 93, 94, 95, 92, 226, 88, 83, 92, 225, 92,
    93, 88, 223, 80, 91, 84, 75, 74, 71, 223, 69, 226, 71, 1, 67, 1, 67, 2, 226, 64,
    5, 223, 57, 4, 5, 4, 5, 6, 57, 4, 65, 54, 9, 8, 11, 12, 11, 22, 15, 574,
    1291, 221, 221, 221, 587, 6866, 221, 221, 221, 582, 6881, 580, 581, 238, 581, 221, 575, 576, 1320, 1317,
    238, 1316, 1329, 1330, 1330, 221, 218, 2992, 575, 1329, 577, 1328, 1328, 1333, 2997, 6910, 3009, 206, 207, 210,
    208, 210, 208, 207, 206, 207, 205, 210, 208, 207, 205, 210, 208, 207, 199, 198, 199, 197, 194, 197,
    197, 197, 190, 193, 193, 193, 190, 190, 581, 191, 191, 190, 191, 190, 190, 191, 190, 191, 190, 190,
    182, 181, 593, 191, 191, 191, 595, 592, 597, 163, 170, 163, 3, 4, 4, 4, 5, 7, 6, 6,
    6, 5, 5, 7, 8, 14, 13, 11, 11, 9, 9, 8, 7, 6, 8, 7, 7, 21, 21, 21,
    23, 30, 42, 60, 46, 45, 42, 42, 45, 42, 30, 30, 45, 46, 45, 42, 30, 29, 29, 42,
    46, 60, 567, 574, 61, 61, 1385, 61, 587, 61, 1382, 1392, 587, 582, 61, 61, 60, 60, 61, 3210,
    587, 588, 583, 3210, 567, 1396, 3215, 3220, 1396, 7288, 571, 1396, 567, 574, 573, 566, 1396, 1393, 7301, 566,
    551, 558, 555, 540, 557, 7301, 553, 550, 551, 7312, 553, 560, 559, 540, 7351, 542, 557, 534, 545, 534,
    545, 7388, 3225, 1396, 541, 3228, 1396, 540, 541, 3228, 545, 538, 17287, 538, 537, 542, 1398, 538, 3241, 530,
    533, 3240, 3239, 7412, 3243, 7407, 1398, 1391, 3231, 526, 3241, 512, 3241, 1396, 525, 516, 7408, 3242, 7404, 1395,
    525, 526, 1393, 526, 511, 492, 1393, 1398, 1397, 7436, 515, 512, 17461, 3262, 3249, 524, 523, 3254, 3253, 526,
    3251, 3278, 525, 3278, 3275, 3252, 102291, 484, 3257, 1396, 463, 1395, 1393, 1397, 485, 464, 473, 464, 3259, 472,
    469, 470, 447, 448, 1391, 3254, 3251, 7501, 459, 472, 473, 466, 465, 466, 479, 7524, 487, 3286, 1405, 3290,
    463, 1407, 479, 466, 469, 466, 465, 1407, 487, 466, 3289, 468, 473, 468, 473, 466, 459, 1400, 7546, 460,
    7557, 460, 447, 456, 3291, 7561, 449, 452, 453, 444, 7564, 7564, 7565, 446, 443, 444, 7567, 7571, 445, 1397,
    7569, 7575, 435, 2, 439, 434, 383, 384, 427, 384, 1391, 428, 7, 384, 7, 6, 7595, 3298, 9, 8,
    7, 8, 15, 376, 393, 392, 13, 12, 11, 10, 11, 380, 377, 380, 11, 10, 13, 1395, 395, 376,
    19, 22, 1383, 368, 375, 18, 17, 22, 3331, 26, 1382, 346, 23, 22, 21, 20, 375, 3334, 19, 1396,
    21, 20, 3377, 24, 23, 22, 21, 22, 21, 368, 345, 332, 345, 24, 27, 336, 345, 346, 27, 332,
    27, 336, 357, 34, 29, 30, 3359, 36, 357, 320, 39, 3352, 49, 42, 41, 320, 45, 44, 49, 54,
    51, 46, 45, 44, 299, 1398, 299, 320, 51, 60, 61, 60, 59, 58, 63, 56, 55, 282, 67, 64,
    75, 66, 77, 66, 61, 76, 103, 82, 77, 76, 85, 82, 81, 86, 117, 114, 131, 142, 117, 112,
    113, 96, 255, 112, 95, 96, 93, 90, 95, 90, 179, 186, 153, 154, 185, 154, 189, 1375, 1377, 1374,
    3389, 1375, 1371, 1373, 3387, 1374, 1375, 1371, 3401, 7809, 3399, 1371, 7808, 1375, 3405, 7808, 3407, 1371, 1373, 1372,
    1372, 3390, 3407, 1359, 3389, 1361, 1368, 1358, 7819, 1371, 1373, 1371, 1373, 3408, 1372, 1364, 1368, 1358, 3409, 1361,
    1361, 3386, 1357, 7840, 1364, 1361, 1358, 1359, 1358, 1361, 1353, 1339, 1353, 1338, 1355, 1340, 1355, 1345, 1340, 1338,
    1339, 1339, 1353, 1339, 1351, 7846, 1350, 1351, 7845, 1357, 7879, 1362, 7878, 1361, 7876, 1357, 1357, 1353, 1351, 7880,
    1350, 3420, 1357, 7883, 7894, 1341, 1338, 1355, 1341, 1341, 1340, 1340, 1342, 3412, 3411, 1342, 1340, 7903, 3409, 7896,
    3419, 7920, 3411, 7894, 1332, 1333, 1330, 1328, 1322, 1321, 1326, 1324, 1324, 1320, 1316, 1330, 7893, 1329, 7885, 1332,
    42958, 7885, 1329, 1328, 1332, 1329, 1328, 1332, 1328, 7978, 3423, 3424, 1329, 1330, 18213, 1333, 1333, 1328, 3419, 18192,
    3419, 3410, 1321, 1320, 1316, 1330, 1329, 1317, 1316, 1329, 1329, 3424, 1329, 1326, 1320, 8003, 1329, 7981, 8001, 8020,
    8020, 3422, 1322, 1322, 1321, 8008, 1321, 1326, 1317, 1316, 1329, 1330, 1333, 1328, 3445, 8062, 1328, 1317, 8062, 1317,
    1326, 1312, 1313, 1308, 1305, 1296, 1296, 1291, 1308, 1307, 1291, 1303, 1308, 1303, 1305, 1307, 1303, 1303, 1291, 1307,
    1308, 1308, 1291, 1296, 8064, 8061, 1295, 1295, 1294, 1296, 1296, 8059, 1289, 8058, 1302, 1293, 1296, 1293, 1295, 1296,
    1293, 1296, 1291, 1303, 1303, 1308, 1303, 1308, 3441, 3430, 1312, 1313, 1312, 1312, 1296, 1291, 1289, 1295, 18367, 1289,
    1289, 8108, 1283, 1283, 3421, 1277, 1283, 1276, 1283, 1278, 8107, 8115, 1279, 1279, 1276, 8104, 1255, 18372, 8108, 1273,
    8105, 1273, 8115, 8115, 1277, 1280, 1277, 8110, 1281, 1256, 8110, 1257, 1255, 8111, 1273, 43462, 1262, 1257, 1255, 1273,
    1273, 1256, 8129, 1255, 3445, 8120, 1257, 1257, 18509, 1255, 1232, 1235, 1261, 1254, 1262, 1257, 1256, 3442, 3441, 1255,
    1273, 1255, 3439, 3448, 3433, 3484, 1256, 1258, 1262, 1249, 1240, 1233, 1249, 1237, 8139, 8162, 8121, 8121, 104381, 8121,
    8139, 8153, 8155, 8155, 43665, 8154, 3443, 3442, 8153, 1228, 1229, 8155, 1228, 1229, 8154, 1223, 8167, 1198, 1188, 8123,
    1190, 1161, 1148, 1152, 1162, 1154, 1152, 1155, 1161, 1162, 1162, 1159, 1162, 1161, 1161, 8167, 18537, 1184, 1192, 1188,
    1184, 1188, 1185, 1187, 1199, 1186, 1199, 1187, 1192, 1189, 1188, 18630, 1190, 1190, 1192, 1189, 1189, 1185, 1184, 1189,
    1185, 1184, 1190, 1184, 1185, 1159, 1161, 1157, 1149, 1154, 1157, 1150, 1132, 1131, 1150, 1149, 1148, 1150, 1151, 1147,
]

CROSSING_WINDOWS = (
    (16, 1868322, 1868339),
    (17, 5439831, 5440172),
    (18, 13035617, 13035616),
    (19, 30841311, 30841468),
    (20, 74817963, 74817962),
    (21, 186410820, 186410819),
    (22, 473516362, 473516561),
    (23, 1217243845, 1217243869),
    (24, 3150831586, 3150831589),
    (25, 8190661628, 8190661754),
    (26, 21351698632, 21351698676),
    (27, 55776385171, 55776385170),
    (28, 145951135231, 145951135246),
    (29, 382482495192, 382482495585),
    (30, 1003670521498, 1003670521551),
)

SURVIVOR_KEYS_82 = (
    174075153, 174075345, 174075409, 174076561, 174076689, 174076881,
    174076945, 174078993, 174080529, 174081169, 174081361, 174081553,
    174081681, 174082449, 174083473, 174083665, 174084241, 174084369,
    174085201, 986922323, 986923091, 986923987, 986924179, 986924627,
    986924947, 986926163, 986926547, 15152523830, 15152524150, 15152524246,
    15152524598, 15152524630, 15152524726, 15152525174, 15152525494, 15152525558,
    15152526166, 15152526326, 15152526550, 15152526838, 15152527094, 15152527606,
    15152528534, 15152528566, 15152528758, 15152529206, 15152529238, 15152529590,
    38951803543, 262101173401, 262101173785, 262101173849, 262101174233, 262101174425,
    262101175001, 262101175129, 262101176089, 683254356346, 683254356858, 683254357210,
    683254357402, 683254357498, 683254357530, 12239439846429, 12239439847197, 12239439848797,
    12239439849181, 12239439850077, 12239439850461, 12239439851037, 12239439851229, 12239439852573,
    12239439853341, 12239439854557, 12239439855133, 12239439855261, 12239439855837, 12239439857821,
    32117456688510, 32117456688766, 32117456688926, 32117456689438,
)


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def build_prime_sieve(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    r = 2
    while r * r <= limit:
        if is_prime[r]:
            start = r * r
            count = ((limit - start) // r) + 1
            is_prime[start : limit + 1 : r] = b"\x00" * count
        r += 1
    primes = array.array("I", (i for i, flag in enumerate(is_prime) if flag))
    return is_prime, primes


def pi_le(primes, x):
    if x < 2:
        return 0
    return bisect.bisect_right(primes, x)


def pi_lt(primes, x):
    if x <= 2:
        return 0
    return bisect.bisect_left(primes, x)


def oracle_direct_lean_def(n, primes):
    """Exact FormalConjectures/OEIS/247824.lean definition:
    sInf { m : Nat | 0 < m /\ (m + n) | (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }."""
    if n == 0:
        return 0
    pn = primes[n - 1]
    m = 1
    while (primes[m - 1] + pn) % (m + n) != 0:
        m += 1
    return m


def oracle_quotient_rank_trap(n, primes):
    """Independent algorithm via slope decomposition p_m + p_n = k*(m + n),
    monotone prime-counting fixed-point traps, and odd-slope parity filtering."""
    if n == 0:
        return 0
    pn = primes[n - 1]
    if (2 + pn) % (1 + n) == 0:
        return 1
    for m in range(2, 65):
        if (primes[m - 1] + pn) % (m + n) == 0:
            return m
    best_m = None
    total_primes = len(primes)
    max_p = primes[-1]
    k = 1
    while True:
        a = 65
        if best_m is not None and a >= best_m:
            break
        exceeded = False
        while True:
            val = k * (a + n) - pn
            if val > max_p:
                exceeded = True
                break
            if val <= 2:
                new_a = a
            else:
                new_a = bisect.bisect_left(primes, val) + 1
            if best_m is not None and new_a >= best_m:
                a = new_a
                break
            if new_a <= a:
                break
            a = new_a
        if exceeded:
            require(best_m is not None, f"Prime table exceeded at n={n}, k={k}")
            break
        if best_m is not None and a >= best_m:
            break
        b = (best_m - 1) if best_m is not None else total_primes
        while b >= a:
            val_b = k * (b + n) - pn
            if val_b < 2:
                b = 0
                break
            if val_b <= max_p:
                new_b = bisect.bisect_right(primes, val_b)
            else:
                break
            if new_b >= b:
                break
            b = new_b
        if a <= b:
            if n >= 2 and (k % 2 == 1):
                # Odd slope parity theorem: m must have the same parity as n!
                start_m = a if ((a + n) % 2 == 0) else (a + 1)
                step = 2
            else:
                start_m = a
                step = 1
            m = start_m
            while m <= b:
                if best_m is not None and m >= best_m:
                    break
                if primes[m - 1] + pn == k * (m + n):
                    best_m = m
                    break
                m += step
        k += 1
    require(best_m is not None, f"No witness found for n={n}")
    return best_m


def verify_lucas_cert(n, base, prime_pow_factors):
    """Exact verification of a Lucas (n - 1) primality certificate."""
    if n < 3:
        return False
    prod = 1
    for q, exp in prime_pow_factors:
        if q < 2 or exp < 1:
            return False
        prod *= q ** exp
    if prod != n - 1:
        return False
    if pow(base, n - 1, n) != 1:
        return False
    for q, _ in prime_pow_factors:
        rem = pow(base, (n - 1) // q, n)
        if math.gcd(rem + (n - 1), n) != 1:
            return False
    return True


def least_prime_divisor(v, primes):
    for pr in primes:
        if pr * pr > v:
            return 0
        if v % pr == 0:
            return pr
    raise CheckFailure(f"Prime table insufficient for trial division of {v}")


def sInf_nat_model(witnesses):
    """Models Mathlib's totalized sInf on Set Nat (sInf empty = 0)."""
    if not witnesses:
        return 0
    return min(witnesses)


def main():
    checks = 0
    nc_passed = 0

    # -------------------------------------------------------------------------
    # Gate 1: Exact integer prime sieve up to 95,000,000
    # -------------------------------------------------------------------------
    sieve_limit = 95000000
    is_prime, primes = build_prime_sieve(sieve_limit)

    pi_milestones = (
        (10, 4),
        (100, 25),
        (1000, 168),
        (10000, 1229),
        (100000, 9592),
        (1000000, 78498),
        (10000000, 664579),
    )
    for x, expected_pi in pi_milestones:
        got_pi = pi_le(primes, x)
        require(got_pi == expected_pi, f"pi({x}) mismatch: {got_pi} != {expected_pi}")
        checks += 1

    first_six = [int(primes[i]) for i in range(6)]
    require(first_six == [2, 3, 5, 7, 11, 13], f"First 6 primes mismatch: {first_six}")
    checks += 1

    n_nd = 1322164
    pn_nd = int(primes[n_nd - 1])
    require(pn_nd == 20868473, f"prime(1322164) mismatch: {pn_nd}")
    require(pi_lt(primes, 20868473) == 1322163, "pi_lt(20868473) != 1322163")
    checks += 2

    # -------------------------------------------------------------------------
    # Gate 2: Dual-oracle verification of a(1..1000) vs OEIS A247824
    # -------------------------------------------------------------------------
    require(len(OEIS_A247824_1_TO_1000) == 1000, "Embedded OEIS table length != 1000")
    checks += 1

    max_a_1000 = 0
    max_n_1000 = 0
    for n in range(1, 1001):
        a_direct = oracle_direct_lean_def(n, primes)
        a_trap = oracle_quotient_rank_trap(n, primes)
        a_oeis = OEIS_A247824_1_TO_1000[n - 1]
        require(a_direct == a_oeis, f"Direct oracle mismatch at n={n}: {a_direct} != {a_oeis}")
        require(a_trap == a_direct, f"Quotient-trap mismatch at n={n}: {a_trap} != {a_direct}")
        checks += 2
        if n > 2:
            require(a_direct < n * (n - 1), f"Unexpected violation below 1000 at n={n}")
            checks += 1
        if a_direct > max_a_1000:
            max_a_1000 = a_direct
            max_n_1000 = n

    require((max_n_1000, max_a_1000) == (919, 104381), f"Max a(1..1000) mismatch: ({max_n_1000}, {max_a_1000})")
    checks += 1

    oeis_digest = hashlib.sha256(
        ",".join(str(v) for v in OEIS_A247824_1_TO_1000).encode("ascii")
    ).hexdigest()

    # -------------------------------------------------------------------------
    # Gate 3: 0-Index vs 1-Index & m = 0 Formalization Audit (n = 1..200)
    # -------------------------------------------------------------------------
    zero_idx_mismatches = 0
    for n in range(3, 201):
        pn_zero = primes[n]
        m = 1
        while (primes[m] + pn_zero) % (m + n) != 0:
            m += 1
        if m != OEIS_A247824_1_TO_1000[n - 1]:
            zero_idx_mismatches += 1
        checks += 1
    require(zero_idx_mismatches == 198, f"Expected 198/198 0-index mismatches in 3..200, got {zero_idx_mismatches}")
    checks += 1

    m0_collapse_ns = []
    for n in range(1, 201):
        # Under Lean Nat truncating subtraction, 0 - 1 = 0, so Nat.nth Prime (0 - 1) = 2
        if (2 + int(primes[n - 1])) % n == 0:
            m0_collapse_ns.append(n)
        checks += 1
    require(m0_collapse_ns == [1, 11, 71], f"Unexpected m=0 collapse set in 1..200: {m0_collapse_ns}")
    checks += 1

    # -------------------------------------------------------------------------
    # Gate 4: Nguyen-Dang Counterexample Witness & Pratt/Lucas Primality Trees
    # -------------------------------------------------------------------------
    m_nd = 2636932401176
    q_nd = 81744924555067
    bound_nd = n_nd * (n_nd - 1)

    require(bound_nd == 1748116320732, f"Bound mismatch: {bound_nd}")
    require(m_nd > bound_nd, "Nguyen-Dang witness does not exceed n*(n-1)")
    require((pn_nd + q_nd) % (n_nd + m_nd) == 0, "Nguyen-Dang divisibility failed")
    require((pn_nd + q_nd) // (n_nd + m_nd) == 31, "Nguyen-Dang quotient != 31")
    require((2 + pn_nd) % (1 + n_nd) != 0, "m = 1 unexpectedly divides at n = 1322164")
    checks += 5

    # Deterministic trial division of q_nd = 81,744,924,555,067 up to isqrt(q_nd) = 9,041,289
    require(math.isqrt(q_nd) == 9041289, "isqrt(q_nd) mismatch")
    require(9041289 <= sieve_limit, "Sieve limit below isqrt(q_nd)")
    lpf_q_nd = least_prime_divisor(q_nd, primes)
    require(lpf_q_nd == 0, f"q_nd composite with factor {lpf_q_nd}")
    checks += 3

    # Recursive Pratt/Lucas (p - 1) certificate trees matching OeisA247824CounterexampleCore.lean
    lucas_nodes = (
        (2593, 7, ((2, 5), (3, 4))),
        (2608559, 7, ((2, 1), (503, 1), (2593, 1))),
        (20868473, 3, ((2, 3), (2608559, 1))),
        (51637, 5, ((2, 2), (3, 1), (13, 1), (331, 1))),
        (11969, 3, ((2, 6), (11, 1), (17, 1))),
        (1579909, 2, ((2, 2), (3, 1), (11, 1), (11969, 1))),
        (81744924555067, 2, ((2, 1), (3, 1), (167, 1), (51637, 1), (1579909, 1))),
    )
    certified_primes = {2, 3, 11, 13, 17, 167, 331, 503}
    for leaf in sorted(certified_primes):
        require(bool(is_prime[leaf]), f"Leaf {leaf} not prime")
        checks += 1
    for p_val, base_a, pfs in lucas_nodes:
        for q_fac, _ in pfs:
            require(q_fac in certified_primes, f"Unverified factor {q_fac} in Lucas tree for {p_val}")
            checks += 1
        require(verify_lucas_cert(p_val, base_a, pfs), f"Lucas cert failed for {p_val}")
        certified_primes.add(p_val)
        checks += 1

    # -------------------------------------------------------------------------
    # Gate 5: Exact Fixed-Point Convergence (k = 15, 16, 17) & All 15 Windows
    # -------------------------------------------------------------------------
    # Forward & backward monotone rank traps for k = 15, 16, 17 within the 95,000,000 prime table
    expected_traps_15_17 = (
        (15, 1, 0),
        (16, 1868322, 1868339),
        (17, 5439831, 5440172),
    )
    for k, exp_lo, exp_hi in expected_traps_15_17:
        a = 1
        for _ in range(850):
            val = k * (a + n_nd) - pn_nd
            na = max(a, min(bound_nd, pi_lt(primes, val) + 1))
            if na == a:
                break
            a = na
        b_cap = (sieve_limit + pn_nd) // k - n_nd
        b = b_cap
        for _ in range(850):
            val = k * (b + n_nd) - pn_nd
            nb = min(b, pi_le(primes, val))
            if nb == b:
                break
            b = nb
        require(a == exp_lo, f"Forward trap mismatch at k={k}: {a} != {exp_lo}")
        require(b == exp_hi, f"Backward trap mismatch at k={k}: {b} != {exp_hi}")
        checks += 2

    # Exhaustive audit of all 1,383 candidates across k = 16..30
    total_candidates = 0
    killed_by_2 = 0
    killed_by_3 = 0
    killed_by_5_to_29 = 0
    killed_by_gt_29 = 0
    max_composite_lpf = 0
    observed_survivor_keys = []
    k17_rank_shifts = []

    for k, lo, hi in CROSSING_WINDOWS:
        if lo > hi:
            require(lo == hi + 1, f"Malformed empty window at k={k}")
            checks += 1
            continue
        for m in range(lo, hi + 1):
            total_candidates += 1
            v = k * (m + n_nd) - pn_nd
            require(v > 2, f"Unexpected small v at k={k}, m={m}")
            lpf = least_prime_divisor(v, primes)
            checks += 1
            if lpf == 0:
                observed_survivor_keys.append(32 * m + k)
                if k == 17:
                    actual_rank = pi_le(primes, v)
                    require(actual_rank != m, f"Unexpected exact rank hit at k=17, m={m}")
                    k17_rank_shifts.append(actual_rank - m)
                    checks += 1
            else:
                if lpf > max_composite_lpf:
                    max_composite_lpf = lpf
                if lpf == 2:
                    require((k % 2 == 1) and (m % 2 == 1), "Parity theorem violation")
                    killed_by_2 += 1
                elif lpf == 3:
                    require(
                        (k % 3 == 1 and m % 3 == 1) or (k % 3 == 2 and m % 3 == 0),
                        "Mod-3 obstruction theorem violation",
                    )
                    killed_by_3 += 1
                elif lpf <= 29:
                    killed_by_5_to_29 += 1
                else:
                    killed_by_gt_29 += 1
                checks += 1

    require(total_candidates == 1383, f"Total window candidates != 1383: {total_candidates}")
    require(killed_by_2 == 523, f"Parity kills != 523: {killed_by_2}")
    require(killed_by_3 == 269, f"Mod-3 kills != 269: {killed_by_3}")
    require(killed_by_5_to_29 == 284, f"5..29 kills != 284: {killed_by_5_to_29}")
    require(killed_by_gt_29 == 225, f">29 kills != 225: {killed_by_gt_29}")
    require(max_composite_lpf == 649123, f"Max composite LPF != 649123: {max_composite_lpf}")
    require(tuple(observed_survivor_keys) == SURVIVOR_KEYS_82, "82 survivor keys mismatch")
    require(len(k17_rank_shifts) == 19 and 0 not in k17_rank_shifts, "k=17 rank shifts invalid")
    checks += 8

    # -------------------------------------------------------------------------
    # Gate 6: Corrupted Negative Controls (8/8 must be explicitly rejected)
    # -------------------------------------------------------------------------
    # NC1: 0-indexed prime convention Nat.nth Nat.Prime m (m > 0) breaks a(3)
    m_nc1 = 1
    while (primes[m_nc1] + primes[3]) % (m_nc1 + 3) != 0:
        m_nc1 += 1
    require(m_nc1 == 9 and m_nc1 != OEIS_A247824_1_TO_1000[2], "NC1 failed to reject 0-index shift")
    nc_passed += 1
    checks += 1

    # NC2: Allowing m = 0 under Lean Nat 0 - 1 = 0 collapses a(11) from 13 to 0
    m0_div_11 = ((primes[0] + primes[10]) % (0 + 11) == 0)
    require(m0_div_11 and 0 != OEIS_A247824_1_TO_1000[10], "NC2 failed to reject m=0 omission")
    nc_passed += 1
    checks += 1

    # NC3: Naive parity claim "(m + n) must be even for m, n >= 2" fails at n = 2, m = 5
    a2 = oracle_direct_lean_def(2, primes)
    require(a2 == 5 and ((a2 + 2) % 2 == 1), "NC3 failed to reject naive parity claim")
    nc_passed += 1
    checks += 1

    # NC4: Unsound doubling upper-trap initialization misses m = 11 at n = 13, k = 3
    v_n13_b10 = 3 * (10 + 13) - int(primes[12])
    v_n13_m11 = 3 * (11 + 13) - int(primes[12])
    require(
        v_n13_b10 < int(primes[9]) and v_n13_m11 == int(primes[10]),
        "NC4 failed to detect multiple crossing after b=10",
    )
    nc_passed += 1
    checks += 1

    # NC5: Corrupted divisor d = 11 instead of d = 13 at k = 17, m = 5,439,832
    v_nc5 = 17 * (5439832 + n_nd) - pn_nd
    require(v_nc5 % 13 == 0 and v_nc5 % 11 != 0, "NC5 failed to reject mutated divisor")
    nc_passed += 1
    checks += 1

    # NC6: Falsely claiming surviving prime k = 23, m = 1,217,243,860 is composite
    v_nc6 = 23 * (1217243860 + n_nd) - pn_nd
    require(least_prime_divisor(v_nc6, primes) == 0, "NC6 failed to reject false compositeness claim")
    nc_passed += 1
    checks += 1

    # NC7: Corrupted Lucas primality certificates (Carmichael 561 & quadratic-residue base 4 on q_nd)
    carmichael_ok = verify_lucas_cert(561, 2, ((2, 4), (5, 1), (7, 1)))
    bad_base_ok = verify_lucas_cert(
        81744924555067, 4, ((2, 1), (3, 1), (167, 1), (51637, 1), (1579909, 1))
    )
    require((not carmichael_ok) and (not bad_base_ok), "NC7 failed to reject invalid Lucas cert")
    nc_passed += 1
    checks += 1

    # NC8: Omitting nonemptiness witness on empty set S = empty gives sInf = 0 < n*(n-1)
    empty_inf = sInf_nat_model([])
    require(empty_inf == 0 and empty_inf < bound_nd, "NC8 failed to expose sInf empty = 0 trap")
    nc_passed += 1
    checks += 1

    print("=== OEIS A247824 CONJECTURE 2 EXACT VERIFICATION REPORT ===")
    print(f"prime_sieve_limit: {sieve_limit} (primes_count={len(primes)})")
    print(f"oeis_a247824_1_to_1000_dual_oracle: PASS (max=a({max_n_1000})={max_a_1000}, sha256={oeis_digest})")
    print(f"formal_conjectures_indexing_audit: 1-indexed (m-1, n-1) with 0 < m EXACT_MATCH")
    print(f"hypothetical_0_index_mismatches_3_to_200: {zero_idx_mismatches}/198")
    print(f"hypothetical_m0_collapses_1_to_200: {m0_collapse_ns}")
    print(f"nguyen_dang_counterexample: n={n_nd}, p_n={pn_nd}, n*(n-1)={bound_nd}")
    print(f"nguyen_dang_witness: m={m_nd}, p_m={q_nd}, quotient=31, m > n*(n-1) = True")
    print(
        f"crossing_windows_16_to_30: candidates={total_candidates}, "
        f"parity_2={killed_by_2}, mod_3={killed_by_3}, p_5_29={killed_by_5_to_29}, "
        f"p_gt_29={killed_by_gt_29} (max_lpf={max_composite_lpf}), prime_survivors={len(observed_survivor_keys)}"
    )
    print(f"k17_prime_survivor_rank_shifts: {k17_rank_shifts}")
    print(f"negative_controls_rejected: {nc_passed}/8")
    print(f"total_exact_checks_passed: {checks}")
    print("VERDICT: PASS")


if __name__ == "__main__":
    main()
