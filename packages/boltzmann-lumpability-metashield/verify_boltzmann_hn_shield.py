#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""SPDX-License-Identifier: MIT

Independent exact-Q cross-check of the BoltzmannLumpability / HarderNarasimhanPolygon /
MetaObserverShield Lean bundle.

Design invariants
- Exact arithmetic only: `int` and `fractions.Fraction`; no float or complex constants and no
  `/` or `//` operator anywhere in this file (division goes through `q_div`).
- Every check goes through `require`, which raises `VerificationFailure` and survives `python -O`.
- Every gated predicate is named `ok_*`, is a pure expression, and is called as the direct
  argument of `require(...)` / `require(not ...)`, one call per line. The companion test
  `test_boltzmann_hn_shield_r5.py` inverts each such call site in turn and confirms that the
  enclosing suite refuses (the expected call sites are pinned in its `GATE_MANIFEST`).
- R5 must-fail controls feed domain-valid failing inputs to the real exported checkers and
  require the exact named refusal code.
- Bundle audit: exact shipped-file set, SPDX headers, CRLF and leak scan, word-boundary scan of
  comment/string-stripped Lean code for escape hatches, exact set equality between the public
  theorems of the four Lean modules and the `#print axioms` lines of `VerifyAxioms.lean`, and an
  AST self-scan of both Python files.
- `main()` additionally runs `lake build` (zero warnings), `lake env lean VerifyAxioms.lean`
  (every audited theorem within `[propext, Quot.sound]`), and checks the SHA-256 manifest in
  `VERIFICATION_RECEIPT.md`.
"""

import ast
from fractions import Fraction
import hashlib
import json
import os
import re
import subprocess
import sys


class VerificationFailure(Exception):
    """Named verification failure with an explicit error code."""

    def __init__(self, code: str, message: str = "") -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require(cond: bool, code: str, message: str = "") -> None:
    if not cond:
        raise VerificationFailure(code, message)


def q(num: int, den: int = 1) -> Fraction:
    if type(num) is not int or type(den) is not int or den <= 0:
        raise VerificationFailure("ERR_INVALID_Q", f"bad rational ({num!r}, {den!r})")
    return Fraction(num, den)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise VerificationFailure("ERR_ZERO_DIV", "division by zero in exact Q")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def ok_refuses(code: str, fn, *args) -> bool:
    """True iff `fn(*args)` raises `VerificationFailure` with exactly `code`."""
    try:
        fn(*args)
    except VerificationFailure as exc:
        return exc.code == code
    return False


def ok_accepts(fn, *args) -> bool:
    """True iff `fn(*args)` completes without raising `VerificationFailure`."""
    try:
        fn(*args)
    except VerificationFailure:
        return False
    return True


def ok_eq(a, b) -> bool:
    return a == b


def ok_lt(a, b) -> bool:
    return a < b


def ok_at_least(count: int, lo: int) -> bool:
    return count >= lo


def ok_empty(items) -> bool:
    return len(items) == 0


def ok_set_eq(a, b) -> bool:
    return set(a) == set(b)


def ok_no_duplicates(items) -> bool:
    return len(set(items)) == len(list(items))


# ============================================================
# Part A: Exact rational Markov lumpability and all-beta rigidity
# ============================================================

def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((A[i][r] * B[r][j] for r in range(len(B))), q(0)) for j in range(len(B[0]))]
        for i in range(len(A))
    ]


def mat_id(n: int) -> list[list[Fraction]]:
    return [[q(1) if i == j else q(0) for j in range(n)] for i in range(n)]


def mat_pow(P: list[list[Fraction]], exp: int) -> list[list[Fraction]]:
    res = mat_id(len(P))
    for _ in range(exp):
        res = mat_mul(P, res)
    return res


def vec_mat_mul(mu: list[Fraction], A: list[list[Fraction]]) -> list[Fraction]:
    return [sum((mu[i] * A[i][j] for i in range(len(mu))), q(0)) for j in range(len(A[0]))]


def part_mat(phi: list[int], num_blocks: int) -> list[list[Fraction]]:
    return [[q(1) if phi[i] == a else q(0) for a in range(num_blocks)] for i in range(len(phi))]


def ok_markov_kernel(P: list[list[Fraction]]) -> bool:
    n = len(P)
    return (
        n > 0
        and all(len(row) == n for row in P)
        and all(x >= 0 for row in P for x in row)
        and all(sum(row, q(0)) == 1 for row in P)
    )


def ok_prob_dist(mu: list[Fraction]) -> bool:
    return all(x >= 0 for x in mu) and sum(mu, q(0)) == 1


def ok_detailed_balance(P: list[list[Fraction]], pi: list[Fraction]) -> bool:
    n = len(P)
    return (
        len(pi) == n
        and ok_prob_dist(pi)
        and all(pi[i] * P[i][j] == pi[j] * P[j][i] for i in range(n) for j in range(n))
    )


def ok_intertwines(P: list[list[Fraction]], phi: list[int], Pbar: list[list[Fraction]]) -> bool:
    V = part_mat(phi, len(Pbar))
    return mat_mul(P, V) == mat_mul(V, Pbar)


def check_intertwiner(P: list[list[Fraction]], phi: list[int], Pbar: list[list[Fraction]]) -> None:
    require(ok_intertwines(P, phi, Pbar), "ERR_INTERTWINER_MISMATCH", "P V != V Pbar")


def eval_poly(coeffs: list[Fraction], x: Fraction) -> Fraction:
    acc = q(0)
    for c in reversed(coeffs):
        acc = c + x * acc
    return acc


def ok_poly_len_bound(edge_polys: list[list[list[Fraction]]], max_cost: int) -> bool:
    return all(len(p) <= max_cost + 1 for row in edge_polys for p in row)


def ok_enough_samples(sample_qs: list[Fraction], max_cost: int) -> bool:
    return len(sample_qs) >= 2 * max_cost + 1


def ok_lumpable_at(edge_polys: list[list[list[Fraction]]], phi: list[int], num_blocks: int, val: Fraction) -> bool:
    """Cleared-denominator lumpability at `val`: F_{i,B} Z_{i'} = F_{i',B} Z_i whenever phi(i) = phi(i')."""
    n = len(edge_polys)
    w = [[eval_poly(edge_polys[i][j], val) for j in range(n)] for i in range(n)]
    Z = [sum(w[i], q(0)) for i in range(n)]
    F = [[sum((w[i][j] for j in range(n) if phi[j] == b), q(0)) for b in range(num_blocks)] for i in range(n)]
    return all(
        F[i][b] * Z[ip] == F[ip][b] * Z[i]
        for i in range(n)
        for ip in range(n)
        if phi[i] == phi[ip]
        for b in range(num_blocks)
    )


def check_boltzmann_all_beta_certificate(
    edge_polys: list[list[list[Fraction]]],
    phi: list[int],
    num_blocks: int,
    max_cost: int,
    sample_qs: list[Fraction],
    test_qs: list[Fraction],
) -> int:
    """Certificate for `boltzmann_lumpability_all_beta`: degree bound, 2*max_cost+1 distinct
    lumpable samples (checked before any fresh parameter), then fresh-parameter predictions."""
    require(ok_poly_len_bound(edge_polys, max_cost), "ERR_POLY_DEG_BOUND", "edge polynomial too long")
    require(ok_no_duplicates(sample_qs), "ERR_DUP_SAMPLE_QS", "sample parameters not distinct")
    require(ok_enough_samples(sample_qs, max_cost), "ERR_INSUFFICIENT_TEMPERATURES", f"{len(sample_qs)} samples")
    for sq in sample_qs:
        require(ok_lumpable_at(edge_polys, phi, num_blocks, sq), "ERR_SAMPLE_Q_NOT_LUMPABLE", f"q={sq}")
    for tq in test_qs:
        require(ok_lumpable_at(edge_polys, phi, num_blocks, tq), "ERR_ALL_BETA_FAILED_NEW_Q", f"q={tq}")
    return len(test_qs)


def boltzmann_kernel(edge_polys: list[list[list[Fraction]]], val: Fraction) -> list[list[Fraction]]:
    n = len(edge_polys)
    out = []
    for i in range(n):
        Zi = sum((eval_poly(edge_polys[i][j], val) for j in range(n)), q(0))
        out.append([q_div(eval_poly(edge_polys[i][j], val), Zi) for j in range(n)])
    return out


P3_WITNESS = [
    [q(2, 3), q(1, 3), q(0)],
    [q(1, 3), q(1, 3), q(1, 3)],
    [q(0), q(1, 3), q(2, 3)],
]
PBAR3_WITNESS = [[q(5, 6), q(1, 6)], [q(1, 3), q(2, 3)]]

# C_max = 1 graph whose discrepancy is Delta(q) = 6 q^2 - 5 q + 1 = (2q - 1)(3q - 1):
# lumpable exactly at q = 1/2 and q = 1/3, not lumpable at q = 2/3.
SHARP_EDGE_POLYS = [
    [[q(1), q(13)], [q(0), q(0)], [q(2), q(6)]],
    [[q(0), q(0)], [q(1), q(1)], [q(1), q(0)]],
    [[q(0), q(0)], [q(0), q(0)], [q(1), q(0)]],
]


def run_suite_part_a() -> dict[str, int]:
    checks = 0

    # A1: 4-state reversible lumpable chain, blocks {0,1} and {2,3}
    P4 = [
        [q(1, 2), q(1, 6), q(1, 3), q(0)],
        [q(1, 6), q(1, 2), q(0), q(1, 3)],
        [q(1, 4), q(0), q(1, 2), q(1, 4)],
        [q(0), q(1, 4), q(1, 4), q(1, 2)],
    ]
    pi4 = [q(3, 14), q(3, 14), q(4, 14), q(4, 14)]
    phi4 = [0, 0, 1, 1]
    Pbar4 = [[q(2, 3), q(1, 3)], [q(1, 4), q(3, 4)]]
    V4 = part_mat(phi4, 2)
    pi4_bar = vec_mat_mul(pi4, V4)
    require(ok_markov_kernel(P4), "ERR_A1_MARKOV")
    require(ok_detailed_balance(P4, pi4), "ERR_A1_DETAILED_BALANCE")
    require(ok_intertwines(P4, phi4, Pbar4), "ERR_A1_INTERTWINER")
    require(ok_markov_kernel(Pbar4), "ERR_A1_LUMPED_MARKOV")
    require(ok_detailed_balance(Pbar4, pi4_bar), "ERR_A1_LUMPED_DETAILED_BALANCE")
    require(ok_eq(vec_mat_mul(pi4_bar, Pbar4), pi4_bar), "ERR_A1_LUMPED_STATIONARY")
    for k in range(9):
        require(ok_eq(mat_mul(mat_pow(P4, k), V4), mat_mul(V4, mat_pow(Pbar4, k))), "ERR_A1_SEMIGROUP", f"k={k}")
    for mu in ([q(1), q(0), q(0), q(0)], [q(1, 5), q(2, 5), q(1, 10), q(3, 10)]):
        for k in range(6):
            lhs = vec_mat_mul(vec_mat_mul(mu, mat_pow(P4, k)), V4)
            rhs = vec_mat_mul(vec_mat_mul(mu, V4), mat_pow(Pbar4, k))
            require(ok_eq(lhs, rhs), "ERR_A1_SHADOW", f"k={k}")
    checks += 1

    # A2: 6-state reversible lumpable chain, 3 blocks of size 2, uneven stationary weights
    P6 = [
        [q(1, 2), q(1, 6), q(1, 6), q(0), q(1, 6), q(0)],
        [q(1, 6), q(1, 2), q(0), q(1, 6), q(0), q(1, 6)],
        [q(1, 5), q(0), q(2, 5), q(1, 5), q(1, 5), q(0)],
        [q(0), q(1, 5), q(1, 5), q(2, 5), q(0), q(1, 5)],
        [q(1, 4), q(0), q(1, 4), q(0), q(1, 4), q(1, 4)],
        [q(0), q(1, 4), q(0), q(1, 4), q(1, 4), q(1, 4)],
    ]
    pi6 = [q(6, 30), q(6, 30), q(5, 30), q(5, 30), q(4, 30), q(4, 30)]
    phi6 = [0, 0, 1, 1, 2, 2]
    Pbar6 = [[q(2, 3), q(1, 6), q(1, 6)], [q(1, 5), q(3, 5), q(1, 5)], [q(1, 4), q(1, 4), q(1, 2)]]
    V6 = part_mat(phi6, 3)
    require(ok_markov_kernel(P6), "ERR_A2_MARKOV")
    require(ok_detailed_balance(P6, pi6), "ERR_A2_DETAILED_BALANCE")
    require(ok_intertwines(P6, phi6, Pbar6), "ERR_A2_INTERTWINER")
    require(ok_detailed_balance(Pbar6, vec_mat_mul(pi6, V6)), "ERR_A2_LUMPED_DETAILED_BALANCE")
    for k in range(7):
        require(ok_eq(mat_mul(mat_pow(P6, k), V6), mat_mul(V6, mat_pow(Pbar6, k))), "ERR_A2_SEMIGROUP", f"k={k}")
    checks += 1

    # A3: all-beta rigidity, C_max = 2, 2*C_max+1 = 5 distinct samples, 8 fresh parameters.
    # Partition functions Z_0 = 2(1+q+q^2), Z_1 = 3(1+q+q^2) differ, yet the graph lumps for all q.
    edge_polys = [
        [[q(2), q(2), q(0)], [q(0), q(0), q(0)], [q(0), q(0), q(2)], [q(0), q(0), q(0)]],
        [[q(0), q(0), q(0)], [q(3), q(3), q(0)], [q(0), q(0), q(0)], [q(0), q(0), q(3)]],
        [[q(1), q(0), q(0)], [q(0), q(0), q(0)], [q(0), q(1), q(1)], [q(0), q(0), q(0)]],
        [[q(0), q(0), q(0)], [q(2), q(0), q(0)], [q(0), q(0), q(0)], [q(0), q(2), q(2)]],
    ]
    sample_qs = [q(1, 5), q(1, 3), q(1, 2), q(2, 3), q(4, 5)]
    fresh_qs = [q(1, 7), q(2, 9), q(3, 4), q(5, 6), q(1), q(2), q(7, 3), q(11, 5)]
    n_fresh = check_boltzmann_all_beta_certificate(edge_polys, phi4, 2, 2, sample_qs, fresh_qs)
    require(ok_eq(n_fresh, 8), "ERR_A3_FRESH_COUNT")
    Pq = boltzmann_kernel(edge_polys, q(3, 4))
    Pbarq = [[sum((Pq[rep][j] for j in range(4) if phi4[j] == b), q(0)) for b in range(2)] for rep in (0, 2)]
    require(ok_markov_kernel(Pq), "ERR_A3_MARKOV")
    require(ok_intertwines(Pq, phi4, Pbarq), "ERR_A3_INTERTWINER")
    require(ok_eq(mat_mul(mat_pow(Pq, 3), V4), mat_mul(V4, mat_pow(Pbarq, 3))), "ERR_A3_POW3")
    checks += 1

    # A4: sharp 3-state obstruction witness (Lean `witness3P`): step 1 agrees, step 2 leaks 1/36
    phi3 = [0, 0, 1]
    V3 = part_mat(phi3, 2)
    mu0 = [q(1, 2), q(1, 2), q(0)]
    PV3 = mat_mul(P3_WITNESS, V3)
    P2V3 = mat_mul(mat_pow(P3_WITNESS, 2), V3)
    require(ok_markov_kernel(P3_WITNESS), "ERR_A4_MARKOV")
    require(ok_detailed_balance(P3_WITNESS, [q(1, 3), q(1, 3), q(1, 3)]), "ERR_A4_DETAILED_BALANCE")
    require(ok_markov_kernel(PBAR3_WITNESS), "ERR_A4_LUMPED_MARKOV")
    require(ok_eq([PV3[0][1], PV3[1][1]], [q(0), q(1, 3)]), "ERR_A4_PV")
    require(ok_eq([P2V3[0][1], P2V3[1][1]], [q(1, 9), q(1, 3)]), "ERR_A4_P2V")
    step1_micro = vec_mat_mul(vec_mat_mul(mu0, P3_WITNESS), V3)
    step1_macro = vec_mat_mul(vec_mat_mul(mu0, V3), PBAR3_WITNESS)
    require(ok_eq(step1_micro, [q(5, 6), q(1, 6)]), "ERR_A4_STEP1_MICRO")
    require(ok_eq(step1_macro, [q(5, 6), q(1, 6)]), "ERR_A4_STEP1_MACRO")
    step2_micro = vec_mat_mul(vec_mat_mul(mu0, mat_pow(P3_WITNESS, 2)), V3)
    step2_macro = vec_mat_mul(vec_mat_mul(mu0, V3), mat_pow(PBAR3_WITNESS, 2))
    require(ok_eq(step2_micro[1], q(2, 9)), "ERR_A4_STEP2_MICRO")
    require(ok_eq(step2_macro[1], q(1, 4)), "ERR_A4_STEP2_MACRO")
    require(ok_eq(step2_macro[1] - step2_micro[1], q(1, 36)), "ERR_A4_LEAK")
    checks += 1

    return {"part_a_suites": checks}


# ============================================================
# Part B: Harder-Narasimhan polygon and polymatroid fibring
# ============================================================

def cross_slope_cmp(r: list[int], d: list[int], a: int, b: int, c: int, e: int) -> int:
    """Exact sign of mu(a, b) - mu(c, e) with cleared denominators."""
    lhs = (d[b] - d[a]) * (r[e] - r[c])
    rhs = (d[e] - d[c]) * (r[b] - r[a])
    return (lhs > rhs) - (lhs < rhs)


def hn_greedy(r: list[int], d: list[int]) -> list[int]:
    """Greedy max-slope, largest-tie-break HN chain (mirrors Lean `hnFiltration`)."""
    n = len(r) - 1
    chain = [0]
    a = 0
    while a < n:
        best = a + 1
        for b in range(a + 2, n + 1):
            if cross_slope_cmp(r, d, a, best, a, b) <= 0:
                best = b
        chain.append(best)
        a = best
    return chain


def hn_andrew_upper_hull(r: list[int], d: list[int]) -> list[int]:
    """Independent Andrew monotone-chain upper concave hull with strictly decreasing slopes."""
    hull: list[int] = []
    for i in range(len(r)):
        while len(hull) >= 2 and cross_slope_cmp(r, d, hull[-1], i, hull[-2], hull[-1]) >= 0:
            hull.pop()
        hull.append(i)
    return hull


def ok_profile_shape(r: list[int], d: list[int]) -> bool:
    return len(r) == len(d) and len(r) >= 1


def ok_rank_strict(r: list[int]) -> bool:
    return all(r[i] < r[i + 1] for i in range(len(r) - 1))


def ok_hn_endpoints(xs: list[int], n: int) -> bool:
    return len(xs) >= 1 and xs[0] == 0 and xs[-1] == n


def ok_strictly_increasing(xs: list[int]) -> bool:
    return all(xs[i] < xs[i + 1] for i in range(len(xs) - 1))


def ok_slopes_strict_dec(r: list[int], d: list[int], xs: list[int]) -> bool:
    return all(cross_slope_cmp(r, d, xs[i + 1], xs[i + 2], xs[i], xs[i + 1]) < 0 for i in range(len(xs) - 2))


def _segment_gap(r: list[int], d: list[int], a: int, b: int, y: int) -> int:
    """(line through a, b evaluated at y) minus d[y], times r[b] - r[a] (> 0)."""
    return (d[b] - d[a]) * (r[y] - r[a]) - (d[y] - d[a]) * (r[b] - r[a])


def ok_semistable(r: list[int], d: list[int], xs: list[int]) -> bool:
    return all(
        _segment_gap(r, d, xs[i], xs[i + 1], y) >= 0
        for i in range(len(xs) - 1)
        for y in range(xs[i] + 1, xs[i + 1])
    )


def ok_global_envelope(r: list[int], d: list[int], xs: list[int]) -> bool:
    return all(_segment_gap(r, d, xs[i], xs[i + 1], y) >= 0 for i in range(len(xs) - 1) for y in range(len(r)))


def ok_strict_outside(r: list[int], d: list[int], xs: list[int]) -> bool:
    return all(
        _segment_gap(r, d, xs[i], xs[i + 1], y) > 0
        for i in range(len(xs) - 1)
        for y in range(len(r))
        if y < xs[i] or y > xs[i + 1]
    )


def ok_subchain_strict_domination(r: list[int], d: list[int], xs: list[int]) -> bool:
    return all(
        _segment_gap(r, d, xs[i], xs[k], xs[j]) < 0
        for i in range(len(xs))
        for j in range(i + 1, len(xs))
        for k in range(j + 1, len(xs))
    )


def verify_hn_filtration(r: list[int], d: list[int], xs: list[int]) -> int:
    """Exact check that `xs` is the HN filtration of the profile `(r, d)`."""
    require(ok_profile_shape(r, d), "ERR_PROFILE_LEN")
    require(ok_rank_strict(r), "ERR_RANK_NOT_MONO")
    require(ok_hn_endpoints(xs, len(r) - 1), "ERR_HN_ENDPOINTS")
    require(ok_strictly_increasing(xs), "ERR_HN_NOT_INC")
    require(ok_slopes_strict_dec(r, d, xs), "ERR_HN_SLOPE_NOT_STRICT_DEC")
    require(ok_semistable(r, d, xs), "ERR_HN_SEMISTABILITY_VIOLATED")
    require(ok_global_envelope(r, d, xs), "ERR_HN_GLOBAL_ENV")
    require(ok_strict_outside(r, d, xs), "ERR_HN_STRICT_OUTSIDE")
    require(ok_subchain_strict_domination(r, d, xs), "ERR_HN_SUBCHAIN_DOM")
    return len(xs)


# ---- Integer polymatroids on Fin m (bitmask subsets), mirroring `RatPolymatroid` ----

HALF = q(1, 2)

# Coverage witness mirroring Lean `fibCoverRow`: ground elements X=0, Y=1, Z=2, U=3, V=4, S=5
# on a 9-point universe.
FIB_ROWS = ((0, 2, 3, 8), (1, 4), (0, 1, 5, 6, 7, 8), (0, 8), (1,), (0, 8))
FIB_X, FIB_Y, FIB_Z, FIB_U, FIB_V, FIB_S = 1, 2, 4, 8, 16, 32


def coverage_ranks(rows) -> list[int]:
    """Rank table h(A) = |union of rows[i] over i in A| for every bitmask A."""
    m = len(rows)
    return [len({e for i in range(m) if (mask >> i) & 1 for e in rows[i]}) for mask in range(1 << m)]


def ok_rank_table(ranks: list[int]) -> bool:
    n = len(ranks)
    return n >= 1 and (n & (n - 1)) == 0 and all(type(v) is int for v in ranks)


def ok_normalized(ranks: list[int]) -> bool:
    return ranks[0] == 0


def ok_monotone(ranks: list[int]) -> bool:
    m = len(ranks).bit_length() - 1
    return all(ranks[a] <= ranks[a | (1 << i)] for a in range(len(ranks)) for i in range(m))


def ok_submodular(ranks: list[int]) -> bool:
    n = len(ranks)
    return all(ranks[a | b] + ranks[a & b] <= ranks[a] + ranks[b] for a in range(n) for b in range(n))


def check_polymatroid(ranks: list[int]) -> int:
    require(ok_rank_table(ranks), "ERR_RANK_TABLE")
    require(ok_normalized(ranks), "ERR_NOT_NORMALIZED")
    require(ok_monotone(ranks), "ERR_NOT_MONOTONE")
    require(ok_submodular(ranks), "ERR_NOT_SUBMODULAR")
    return len(ranks)


def cond_mutual_info(ranks: list[int], a: int, b: int, c: int) -> int:
    """I_h(A : B | C) = h(A u C) + h(B u C) - h(A u B u C) - h(C)."""
    return ranks[a | c] + ranks[b | c] - ranks[a | b | c] - ranks[c]


def ruzsa_dist(ranks: list[int], x: int, y: int, z: int) -> Fraction:
    """d_h(X, Y; Z) = h(Z) - (h(X) + h(Y)) * 1/2."""
    return q(ranks[z]) - HALF * (q(ranks[x]) + q(ranks[y]))


def joint_ruzsa_dist(ranks: list[int], x: int, y: int) -> Fraction:
    return ruzsa_dist(ranks, x, y, x | y)


def cond_ruzsa_dist(ranks: list[int], x: int, u: int, y: int, v: int, z: int) -> Fraction:
    w = u | v
    return (q(ranks[z | w]) - q(ranks[w])) - HALF * ((q(ranks[x | u]) - q(ranks[u])) + (q(ranks[y | v]) - q(ranks[v])))


def ok_fibring_hypotheses(ranks: list[int], x: int, y: int, z: int, u: int, v: int, s: int) -> bool:
    return (
        ranks[x | u] == ranks[x]
        and ranks[y | v] == ranks[y]
        and ranks[z | s] == ranks[z]
        and ranks[u | v | s] == ranks[u | v]
    )


def ok_fibring_identity(ranks: list[int], x: int, y: int, z: int, u: int, v: int, s: int) -> bool:
    return ruzsa_dist(ranks, x, y, z) == (
        ruzsa_dist(ranks, u, v, s) + cond_ruzsa_dist(ranks, x, u, y, v, z) + q(cond_mutual_info(ranks, z, u | v, s))
    )


def ok_fibring_drop(ranks: list[int], x: int, y: int, z: int, u: int, v: int, s: int) -> bool:
    return ruzsa_dist(ranks, u, v, s) + cond_ruzsa_dist(ranks, x, u, y, v, z) <= ruzsa_dist(ranks, x, y, z)


def ok_joint_fibring(ranks: list[int], x: int, y: int, u: int, v: int) -> bool:
    return joint_ruzsa_dist(ranks, x, y) == joint_ruzsa_dist(ranks, u, v) + cond_ruzsa_dist(ranks, x, u, y, v, x | y)


def ok_nonneg(val) -> bool:
    return val >= 0


def check_fibring(ranks: list[int], x: int, y: int, z: int, u: int, v: int, s: int) -> int:
    """Mirror of `polymatroid_fibring_identity` / `polymatroid_fibring_drop_le`; returns the defect."""
    check_polymatroid(ranks)
    require(ok_fibring_hypotheses(ranks, x, y, z, u, v, s), "ERR_FIBRING_HYPOTHESIS")
    require(ok_nonneg(cond_mutual_info(ranks, z, u | v, s)), "ERR_CMI_NEGATIVE")
    require(ok_fibring_identity(ranks, x, y, z, u, v, s), "ERR_FIBRING_IDENTITY")
    require(ok_fibring_drop(ranks, x, y, z, u, v, s), "ERR_FIBRING_DROP")
    return cond_mutual_info(ranks, z, u | v, s)


def lcg_next(seed: int) -> int:
    return (1103515245 * seed + 12345) & 0x7FFFFFFF


def random_fibring_rows(seed: int, universe: int) -> tuple[tuple[tuple[int, ...], ...], int]:
    """Coverage rows (X, Y, Z, U, V, S) with U in X, V in Y, S in Z and S in U u V by construction."""
    picks = []
    for _ in range(5):
        seed = lcg_next(seed)
        picks.append({e for e in range(universe) if (seed >> e) & 1})
    u_set, v_set, x_extra, y_extra, z_extra = picks
    seed = lcg_next(seed)
    s_set = {e for e in sorted(u_set | v_set) if (seed >> e) & 1}
    rows = (u_set | x_extra, v_set | y_extra, s_set | z_extra, u_set, v_set, s_set)
    return tuple(tuple(sorted(r)) for r in rows), seed


HN_PROFILES_FIXED: list[tuple[list[int], list[int]]] = [
    ([0, 1], [0, 5]),
    ([0, 1, 2], [0, 3, 4]),
    ([0, 1, 2], [0, 1, 4]),
    ([0, 1, 2], [0, 2, 4]),
    ([0, 2, 5, 7, 11], [0, 10, 16, 17, 9]),
    ([0, 1, 2, 3, 4, 5], [0, 6, 10, 14, 15, 10]),
    ([-4, -1, 0, 3, 8, 12], [-5, 4, 5, 11, 16, 14]),
    ([0, 1, 2, 3, 4, 5, 6], [0, 10, 5, 12, 11, 14, 13]),
]


def hn_profiles() -> list[tuple[list[int], list[int]]]:
    profiles = list(HN_PROFILES_FIXED)
    seed = 20261201
    for t in range(32):
        r = [0]
        d = [0]
        for _ in range(3 + (t % 9)):
            seed = lcg_next(seed)
            r.append(r[-1] + 1 + (seed % 5))
            seed = lcg_next(seed)
            d.append(d[-1] + (seed % 19) - 7)
        profiles.append((r, d))
    return profiles


def run_suite_part_b() -> dict[str, int]:
    profiles = hn_profiles()
    for r, d in profiles:
        xs = hn_greedy(r, d)
        require(ok_eq(xs, hn_andrew_upper_hull(r, d)), "ERR_HN_ALGO_DISAGREE", f"{r} {d}")
        verify_hn_filtration(r, d, xs)
    require(ok_eq(len(profiles), 40), "ERR_HN_PROFILE_COUNT")
    # Strictly diminishing unit marginals give the full chain (`strictly_concave_full_chain_is_unique_hn`).
    require(ok_eq(hn_greedy([0, 1, 2, 3, 4], [0, 4, 7, 9, 10]), [0, 1, 2, 3, 4]), "ERR_SUBMOD_FULL_CHAIN")

    # Concrete fibring witness: same cover table as Lean `fibWitness`.
    ranks = coverage_ranks(FIB_ROWS)
    defect = check_fibring(ranks, FIB_X, FIB_Y, FIB_Z, FIB_U, FIB_V, FIB_S)
    require(ok_eq(defect, 1), "ERR_FIB_DEFECT_VALUE")
    require(ok_eq(ruzsa_dist(ranks, FIB_X, FIB_Y, FIB_Z), q(3)), "ERR_FIB_D_XY")
    require(ok_eq(ruzsa_dist(ranks, FIB_U, FIB_V, FIB_S), q(1, 2)), "ERR_FIB_D_UV")
    require(ok_eq(cond_ruzsa_dist(ranks, FIB_X, FIB_U, FIB_Y, FIB_V, FIB_Z), q(3, 2)), "ERR_FIB_D_COND")
    drop_lhs = ruzsa_dist(ranks, FIB_U, FIB_V, FIB_S) + cond_ruzsa_dist(ranks, FIB_X, FIB_U, FIB_Y, FIB_V, FIB_Z)
    require(ok_lt(drop_lhs, ruzsa_dist(ranks, FIB_X, FIB_Y, FIB_Z)), "ERR_FIB_STRICT_DROP")
    require(ok_joint_fibring(ranks, FIB_X, FIB_Y, FIB_U, FIB_V), "ERR_FIB_JOINT_SPECIAL_CASE")

    # Random coverage polymatroids satisfying the determinacy hypotheses by construction.
    seed = 4242
    positive = 0
    for _ in range(20):
        rows, seed = random_fibring_rows(seed, 10)
        rk = coverage_ranks(rows)
        dfct = check_fibring(rk, FIB_X, FIB_Y, FIB_Z, FIB_U, FIB_V, FIB_S)
        require(ok_joint_fibring(rk, FIB_X, FIB_Y, FIB_U, FIB_V), "ERR_RANDOM_JOINT_SPECIAL_CASE")
        positive += dfct > 0
    require(ok_at_least(positive, 1), "ERR_RANDOM_FIB_ALL_DEGENERATE")
    return {
        "part_b_profiles": len(profiles),
        "part_b_submod_pairs": len(ranks) * len(ranks),
        "part_b_random_fibrings": 20,
        "part_b_random_positive_defect": positive,
    }


# ============================================================
# Part C: axiom-profile classifier, ctorIdx filter, non-vacuity, verdict schema
# ============================================================

TIER_RANK = {"Tier0_PureInit": 0, "Tier1_Classical": 1, "Rejected_Unsound": 2}
TIER0_AXIOMS = frozenset({"propext", "Quot.sound"})
CLASSICAL_AXIOMS = frozenset({"Classical.choice"})


def classify_axiom(ax: str) -> str:
    return "Tier0_PureInit" if ax in TIER0_AXIOMS else ("Tier1_Classical" if ax in CLASSICAL_AXIOMS else "Rejected_Unsound")


def tier_join(t1: str, t2: str) -> str:
    return t2 if TIER_RANK[t1] <= TIER_RANK[t2] else t1


def classify_profile(axioms: list[str]) -> str:
    acc = "Tier0_PureInit"
    for ax in axioms:
        acc = tier_join(acc, classify_axiom(ax))
    return acc


def ok_tier0(tier: str) -> bool:
    return tier == "Tier0_PureInit"


def require_tier0_pure_init(axioms: list[str]) -> str:
    """Public gate: refuse unless every axiom is `propext` or `Quot.sound`."""
    tier = classify_profile(axioms)
    require(ok_tier0(tier), f"ERR_TIER_{tier}", f"classified as {tier}: {axioms}")
    return tier


def is_decl_safe(name: str, is_compiler_generated: bool, is_unsafe: bool, impl_kind: str, tag: str = "") -> bool:
    return (not is_unsafe) and (
        impl_kind == "none"
        or (impl_kind == "compilerCtorIdx" and is_compiler_generated and tag != "" and name == tag + ".ctorIdx._impl")
    )


def ok_decl_safe(decl: tuple[str, bool, bool, str, str]) -> bool:
    return is_decl_safe(*decl)


def require_decl_safe(decl: tuple[str, bool, bool, str, str]) -> bool:
    """Public gate: refuse any declaration record outside the fail-closed allowlist."""
    require(ok_decl_safe(decl), "ERR_UNSAFE_DECL_ESCAPE", f"unsafe escape {decl}")
    return True


def classify_audit(axioms: list[str], decls: list[tuple[str, bool, bool, str, str]]) -> str:
    return classify_profile(axioms) if all(is_decl_safe(*d) for d in decls) else "Rejected_Unsound"


def eval_prop(expr: tuple, env: dict[int, bool]) -> bool:
    match expr:
        case ("tt",):
            return True
        case ("ff",):
            return False
        case ("atom", k):
            return bool(env.get(k, False))
        case ("not", e):
            return not eval_prop(e, env)
        case ("and", e1, e2):
            return eval_prop(e1, env) and eval_prop(e2, env)
        case ("or", e1, e2):
            return eval_prop(e1, env) or eval_prop(e2, env)
        case ("imp", e1, e2):
            return (not eval_prop(e1, env)) or eval_prop(e2, env)
    raise VerificationFailure("ERR_BAD_EXPR", f"unknown expression {expr!r}")


def ok_not_self_assuming(hyps: list[tuple], goal: tuple) -> bool:
    return goal not in hyps


def ok_no_false_premise(hyps: list[tuple]) -> bool:
    return ("ff",) not in hyps


def ok_not_tt_goal(goal: tuple) -> bool:
    return goal != ("tt",)


def ok_hyps_satisfied(hyps: list[tuple], env: dict[int, bool]) -> bool:
    return all(eval_prop(h, env) for h in hyps)


def check_non_vacuous_stmt(hyps: list[tuple], goal: tuple, witness_env: dict[int, bool]) -> bool:
    """Mirror of Lean `checkNonVacuousStmt` (R4, R5, R6, syntactic R7, witness satisfiability)."""
    require(ok_not_self_assuming(hyps, goal), "ERR_SELF_ASSUMPTION_R4")
    require(ok_no_false_premise(hyps), "ERR_VACUOUS_FALSE_PREMISE")
    require(ok_no_duplicates(hyps), "ERR_DUP_PREMISE_R6")
    require(ok_not_tt_goal(goal), "ERR_TAUTOLOGY_GOAL_R7")
    require(ok_hyps_satisfied(hyps, witness_env), "ERR_VACUOUS_UNSAT_HYPS")
    return True


# Claim-verdict JSON schema (13 required keys, exact key sets, no duplicate keys, no NaN/Infinity).
FCA_VERDICTS = frozenset({"faithful", "weaker", "stronger", "different", "does not build"})
FCA_TEXT_FIELDS = ("source_repo", "claim", "claim_link", "command", "output_summary", "reviewer")
FCA_OBJECT_FIELDS = {
    "lab_statement": ("file", "name", "lean"),
    "independent_statement": ("lean", "source", "author"),
    "tool": ("name", "version", "lean_version"),
}
FCA_REQUIRED = ("id", "source_commit", "verdict", "axioms", *FCA_TEXT_FIELDS, *FCA_OBJECT_FIELDS)
FCA_UNBUILT_VERDICT = "does not build"
FCA_PLACEHOLDER_MARKERS = ("pending", "not-run")


def _unique_json_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    keys = [k for k, _ in pairs]
    require(ok_no_duplicates(keys), "ERR_JSON_DUP_KEY", f"duplicate JSON key in {keys}")
    return dict(pairs)


def _reject_json_const(val: str) -> object:
    raise VerificationFailure("ERR_JSON_NONSTD_CONST", f"non-JSON constant {val!r}")


def ok_is_dict(val) -> bool:
    return isinstance(val, dict)


def ok_has_keys(data: dict, keys) -> bool:
    return set(keys) <= set(data)


def ok_only_keys(data: dict, keys) -> bool:
    return set(data) <= set(keys)


def ok_expected_id(data: dict, expected_id: str) -> bool:
    return isinstance(data["id"], str) and expected_id != "" and data["id"] == expected_id


def ok_commit(val) -> bool:
    return isinstance(val, str) and re.fullmatch(r"[0-9a-fA-F]{40}", val) is not None


def ok_verdict(val) -> bool:
    return isinstance(val, str) and val in FCA_VERDICTS


def ok_text_or_null(val) -> bool:
    return val is None or isinstance(val, str)


def ok_obj_or_null(val) -> bool:
    return val is None or isinstance(val, dict)


def ok_axioms_field(val) -> bool:
    return val is None or (isinstance(val, list) and all(isinstance(a, str) for a in val))


def ok_nonempty_text(val) -> bool:
    return isinstance(val, str) and val.strip() != ""


def ok_final_tool_version(tool) -> bool:
    return (
        isinstance(tool, dict)
        and ok_nonempty_text(tool.get("version"))
        and not any(m in tool["version"].lower() for m in FCA_PLACEHOLDER_MARKERS)
    )


def ok_built_requirement(verdict: str, satisfied: bool) -> bool:
    """A verdict other than `does not build` claims a completed build, so `satisfied` must hold."""
    return verdict == FCA_UNBUILT_VERDICT or satisfied


def validate_fca_verdict_json(raw_json: str, expected_id: str) -> str:
    try:
        data = json.loads(raw_json, object_pairs_hook=_unique_json_pairs, parse_constant=_reject_json_const)
    except (ValueError, RecursionError) as exc:
        raise VerificationFailure("ERR_JSON_PARSE", str(exc)) from exc
    require(ok_is_dict(data), "ERR_SCHEMA_NOT_OBJ")
    require(ok_has_keys(data, FCA_REQUIRED), "ERR_SCHEMA_MISSING_FIELD", f"{sorted(set(FCA_REQUIRED) - set(data))}")
    require(ok_only_keys(data, FCA_REQUIRED), "ERR_SCHEMA_UNKNOWN_KEY", f"{sorted(set(data) - set(FCA_REQUIRED))}")
    require(ok_expected_id(data, expected_id), "ERR_SCHEMA_ID")
    require(ok_commit(data["source_commit"]), "ERR_SCHEMA_COMMIT")
    require(ok_verdict(data["verdict"]), "ERR_SCHEMA_VERDICT")
    for f in FCA_TEXT_FIELDS:
        require(ok_text_or_null(data[f]), "ERR_SCHEMA_TEXT", f)
    for obj_key, sub_keys in FCA_OBJECT_FIELDS.items():
        val = data[obj_key]
        require(ok_obj_or_null(val), "ERR_SCHEMA_OBJ", obj_key)
        sub = val if isinstance(val, dict) else dict.fromkeys(sub_keys)
        require(ok_has_keys(sub, sub_keys), "ERR_SCHEMA_SUBFIELD", obj_key)
        require(ok_only_keys(sub, sub_keys), "ERR_SCHEMA_SUB_UNKNOWN_KEY", obj_key)
        for sk in sub_keys:
            require(ok_text_or_null(sub[sk]), "ERR_SCHEMA_SUBTEXT", f"{obj_key}.{sk}")
    require(ok_axioms_field(data["axioms"]), "ERR_SCHEMA_AXIOMS")
    verdict = data["verdict"]
    require(ok_built_requirement(verdict, data["axioms"] is not None), "ERR_SCHEMA_BUILT_AXIOMS")
    require(ok_built_requirement(verdict, ok_nonempty_text(data["reviewer"])), "ERR_SCHEMA_BUILT_REVIEWER")
    require(ok_built_requirement(verdict, data["lab_statement"] is not None), "ERR_SCHEMA_BUILT_LAB")
    require(ok_built_requirement(verdict, data["independent_statement"] is not None), "ERR_SCHEMA_BUILT_INDEPENDENT")
    require(ok_built_requirement(verdict, ok_final_tool_version(data["tool"])), "ERR_SCHEMA_BUILT_TOOL_VERSION")
    return verdict


def valid_verdict_packet() -> dict:
    """Fully populated, schema-valid `faithful` packet about a theorem of this bundle (fixture)."""
    return {
        "id": "polymatroid-fibring-drop",
        "source_repo": "https://example.org/lean-claims",
        "source_commit": "0123456789abcdef0123456789abcdef01234567",
        "claim": "Under the four fibring determinacy hypotheses, d(U,V;S) + d(X|U;Y|V;Z) <= d(X,Y;Z).",
        "claim_link": "https://example.org/lean-claims/HarderNarasimhanPolygon.lean",
        "lab_statement": {
            "file": "HarderNarasimhanPolygon.lean",
            "name": "HarderNarasimhanPolygon.RatPolymatroid.polymatroid_fibring_drop_le",
            "lean": "P.ruzsaDist U V S + P.condRuzsaDist X U Y V Z <= P.ruzsaDist X Y Z",
        },
        "independent_statement": {
            "lean": "ruzsa(U,V;S) + condRuzsa(X|U;Y|V;Z) <= ruzsa(X,Y;Z)",
            "source": "polymatroid form of the fibring identity",
            "author": "independent-reviewer",
        },
        "tool": {"name": "lean", "version": "4.36.0", "lean_version": "leanprover/lean4:v4.36.0"},
        "command": "lake env lean VerifyAxioms.lean",
        "output_summary": "depends on axioms: [propext, Quot.sound]",
        "axioms": ["propext", "Quot.sound"],
        "verdict": "faithful",
        "reviewer": "independent-reviewer",
    }


def unbuilt_verdict_packet() -> dict:
    pkt = valid_verdict_packet()
    pkt.update(
        {
            "id": "unbuilt-claim",
            "verdict": FCA_UNBUILT_VERDICT,
            "axioms": None,
            "reviewer": None,
            "independent_statement": None,
            "tool": {"name": "lean", "version": "not-run", "lean_version": None},
        }
    )
    return pkt


def run_suite_part_c() -> dict[str, int]:
    # C1: exhaustive 128-subset classifier soundness and single-element monotonicity
    universe = ["propext", "Quot.sound", "Classical.choice", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "MyAxiom"]
    for mask in range(1 << len(universe)):
        subset = [universe[i] for i in range(len(universe)) if (mask >> i) & 1]
        tier = classify_profile(subset)
        unknown = any(a not in TIER0_AXIOMS | CLASSICAL_AXIOMS for a in subset)
        expected = "Rejected_Unsound" if unknown else ("Tier1_Classical" if "Classical.choice" in subset else "Tier0_PureInit")
        require(ok_eq(tier, expected), "ERR_CLASSIFY", f"{subset}")
        for ax in universe:
            require(ok_at_least(TIER_RANK[classify_profile(subset + [ax])], TIER_RANK[tier]), "ERR_CLASSIFY_MONO")
    # C2: genuine compiler-generated ctorIdx._impl record accepted; mixed audit stays Tier0
    good_decl = ("MetaObserverShield.AxiomTier.ctorIdx._impl", True, False, "compilerCtorIdx", "MetaObserverShield.AxiomTier")
    require(ok_decl_safe(good_decl), "ERR_CTORIDX_FALSE_REJECT")
    require(ok_tier0(require_tier0_pure_init(["propext", "Quot.sound"])), "ERR_TIER0_FALSE_REJECT")
    audit = classify_audit(["propext", "Quot.sound"], [("RatQ.add_comm", False, False, "none", ""), good_decl])
    require(ok_tier0(audit), "ERR_AUDIT_TIER0")
    # C3: non-vacuity positive instances (Lean `valid_modus_ponens_accepted`, `fibring_skeleton_accepted`)
    env_all = {k: True for k in range(5)}
    require(ok_accepts(check_non_vacuous_stmt, [("atom", 0), ("imp", ("atom", 0), ("atom", 1))], ("atom", 1), env_all),
            "ERR_NV_MP")
    fib_hyps = [("atom", 0), ("atom", 1), ("atom", 2), ("atom", 3),
                ("imp", ("and", ("and", ("atom", 0), ("atom", 1)), ("and", ("atom", 2), ("atom", 3))), ("atom", 4))]
    require(ok_accepts(check_non_vacuous_stmt, fib_hyps, ("atom", 4), env_all), "ERR_NV_FIBRING_SKELETON")
    # R7 is syntactic (Lean `r7_syntactic_scope`): a non-literal tautology goal is accepted.
    require(ok_accepts(check_non_vacuous_stmt, [("atom", 1)], ("or", ("atom", 0), ("not", ("atom", 0))), env_all),
            "ERR_NV_R7_SCOPE")
    # C4: schema validator on fully populated positive packets
    require(ok_eq(validate_fca_verdict_json(json.dumps(valid_verdict_packet()), "polymatroid-fibring-drop"), "faithful"),
            "ERR_SCHEMA_POSITIVE")
    require(ok_eq(validate_fca_verdict_json(json.dumps(unbuilt_verdict_packet()), "unbuilt-claim"), FCA_UNBUILT_VERDICT),
            "ERR_SCHEMA_POSITIVE_UNBUILT")
    return {"part_c_subsets": 1 << len(universe)}


# ============================================================
# R5 must-fail controls (domain-valid inputs, exact refusal codes, real exported checkers)
# ============================================================

def _faithful_variant(**changes) -> str:
    pkt = valid_verdict_packet()
    pkt.update(changes)
    return json.dumps(pkt)


def _nested_extra_key_packet() -> str:
    pkt = valid_verdict_packet()
    pkt["tool"] = dict(pkt["tool"], build_host="x")
    return json.dumps(pkt)


def _dup_key_packet() -> str:
    raw = json.dumps(valid_verdict_packet())
    return raw[:-1] + ', "id": "polymatroid-fibring-drop"}'


def _nan_packet() -> str:
    return json.dumps(valid_verdict_packet() | {"output_summary": "@@NAN@@"}).replace('"@@NAN@@"', "NaN")


def run_r5_must_fail_suite() -> dict[str, int]:
    pid = "polymatroid-fibring-drop"
    good_tool = valid_verdict_packet()["tool"]
    # R5-1: non-lumpable 3-state reversible chain
    require(ok_refuses("ERR_INTERTWINER_MISMATCH", check_intertwiner, P3_WITNESS, [0, 0, 1], PBAR3_WITNESS), "R5_1")
    # R5-2: sharp C_max = 1 graph agrees at 2 = 2*C_max parameters (1/2, 1/3): certificate refused as too short
    require(ok_refuses("ERR_INSUFFICIENT_TEMPERATURES", check_boltzmann_all_beta_certificate,
                       SHARP_EDGE_POLYS, [0, 0, 1], 2, 1, [q(1, 2), q(1, 3)], [q(2, 3)]), "R5_2")
    # R5-3: ... and adding the third parameter 2/3 exposes non-lumpability
    require(ok_refuses("ERR_SAMPLE_Q_NOT_LUMPABLE", check_boltzmann_all_beta_certificate,
                       SHARP_EDGE_POLYS, [0, 0, 1], 2, 1, [q(1, 2), q(1, 3), q(2, 3)], []), "R5_3")
    require(not ok_lumpable_at(SHARP_EDGE_POLYS, [0, 0, 1], 2, q(2, 3)), "R5_3_DIRECT")
    # R5-4, R5-5: HN chains with increasing slopes / omitting an extreme vertex
    require(ok_refuses("ERR_HN_SLOPE_NOT_STRICT_DEC", verify_hn_filtration, [0, 1, 2], [0, 1, 4], [0, 1, 2]), "R5_4")
    require(ok_refuses("ERR_HN_SEMISTABILITY_VIOLATED", verify_hn_filtration, [0, 1, 2], [0, 3, 4], [0, 2]), "R5_5")
    # R5-6..9: axiom profiles outside Tier 0
    require(ok_refuses("ERR_TIER_Rejected_Unsound", require_tier0_pure_init, ["propext", "Quot.sound", "sorryAx"]), "R5_6")
    require(ok_refuses("ERR_TIER_Rejected_Unsound", require_tier0_pure_init, ["propext", "Lean.ofReduceBool"]), "R5_7")
    require(ok_refuses("ERR_TIER_Rejected_Unsound", require_tier0_pure_init, ["Lean.trustCompiler"]), "R5_8")
    require(ok_refuses("ERR_TIER_Tier1_Classical", require_tier0_pure_init, ["propext", "Classical.choice"]), "R5_9")
    # R5-10..13: forged / unsafe ctorIdx._impl escapes
    require(ok_refuses("ERR_UNSAFE_DECL_ESCAPE", require_decl_safe,
                       ("Evil.ctorIdx._impl", True, False, "userImplementedBy", "fakeImpl")), "R5_10")
    require(ok_refuses("ERR_UNSAFE_DECL_ESCAPE", require_decl_safe,
                       ("Evil.ctorIdx._impl", True, True, "compilerCtorIdx", "Evil")), "R5_11")
    require(ok_refuses("ERR_UNSAFE_DECL_ESCAPE", require_decl_safe,
                       ("Evil.ctorIdx._impl", False, False, "compilerCtorIdx", "Evil")), "R5_12")
    require(ok_refuses("ERR_UNSAFE_DECL_ESCAPE", require_decl_safe,
                       ("Evil.c_stub", False, False, "externStub", "evil_c")), "R5_13")
    # R5-14..18: non-vacuity rules
    env = {0: True, 1: True, 2: True}
    require(ok_refuses("ERR_VACUOUS_FALSE_PREMISE", check_non_vacuous_stmt, [("ff",)], ("atom", 0), env), "R5_14")
    require(ok_refuses("ERR_VACUOUS_UNSAT_HYPS", check_non_vacuous_stmt,
                       [("atom", 0), ("not", ("atom", 0))], ("atom", 1), env), "R5_15")
    require(ok_refuses("ERR_SELF_ASSUMPTION_R4", check_non_vacuous_stmt, [("atom", 0)], ("atom", 0), env), "R5_16")
    require(ok_refuses("ERR_DUP_PREMISE_R6", check_non_vacuous_stmt,
                       [("atom", 0), ("atom", 2), ("atom", 0)], ("atom", 1), env), "R5_17")
    require(ok_refuses("ERR_TAUTOLOGY_GOAL_R7", check_non_vacuous_stmt, [("atom", 0)], ("tt",), env), "R5_18")
    # R5-19..26: verdict JSON (all otherwise schema-valid)
    require(ok_refuses("ERR_JSON_DUP_KEY", validate_fca_verdict_json, _dup_key_packet(), pid), "R5_19")
    require(ok_refuses("ERR_JSON_NONSTD_CONST", validate_fca_verdict_json, _nan_packet(), pid), "R5_20")
    require(ok_refuses("ERR_SCHEMA_COMMIT", validate_fca_verdict_json, _faithful_variant(source_commit="deadbeef"), pid), "R5_21")
    require(ok_refuses("ERR_SCHEMA_UNKNOWN_KEY", validate_fca_verdict_json, _faithful_variant(build="ok"), pid), "R5_22")
    require(ok_refuses("ERR_SCHEMA_SUB_UNKNOWN_KEY", validate_fca_verdict_json, _nested_extra_key_packet(), pid), "R5_23")
    require(ok_refuses("ERR_SCHEMA_BUILT_AXIOMS", validate_fca_verdict_json, _faithful_variant(axioms=None), pid), "R5_24")
    require(ok_refuses("ERR_SCHEMA_BUILT_TOOL_VERSION", validate_fca_verdict_json,
                       _faithful_variant(tool=dict(good_tool, version="pending-sandbox-build")), pid), "R5_25")
    require(ok_refuses("ERR_SCHEMA_BUILT_REVIEWER", validate_fca_verdict_json, _faithful_variant(reviewer=None), pid), "R5_26")
    # R5-27..29: polymatroid controls
    sq_ranks = [bin(a).count("1") ** 2 for a in range(64)]
    require(ok_refuses("ERR_NOT_SUBMODULAR", check_polymatroid, sq_ranks), "R5_27")
    bad_rows = ((0,), (1,), (0, 1, 2), (3,), (1,), (0,))
    bad_ranks = coverage_ranks(bad_rows)
    require(ok_refuses("ERR_FIBRING_HYPOTHESIS", check_fibring, bad_ranks, FIB_X, FIB_Y, FIB_Z, FIB_U, FIB_V, FIB_S), "R5_28")
    require(not ok_fibring_identity(bad_ranks, FIB_X, FIB_Y, FIB_Z, FIB_U, FIB_V, FIB_S), "R5_29")
    return {"r5_must_fail_checks_refused": 30}


# ============================================================
# Part D: bundle audit (files, SPDX, leaks, Lean static scan, theorem coverage, AST self-scan)
# ============================================================

LEAN_MODULES = ("RatQ.lean", "BoltzmannLumpability.lean", "HarderNarasimhanPolygon.lean", "MetaObserverShield.lean")
VERIFY_AXIOMS_FILE = "VerifyAxioms.lean"
RECEIPT_FILE = "VERIFICATION_RECEIPT.md"
PY_FILES = ("verify_boltzmann_hn_shield.py", "test_boltzmann_hn_shield_r5.py")
BUNDLE_FILES = (
    "ATTRIBUTION.md", "BoltzmannLumpability.lean", "HarderNarasimhanPolygon.lean", "LICENSE",
    "MetaObserverShield.lean", "RatQ.lean", RECEIPT_FILE, VERIFY_AXIOMS_FILE, "lake-manifest.json",
    "lakefile.toml", "lean-toolchain", *PY_FILES,
)
SPDX_SUFFIXES = (".lean", ".py", ".toml", ".md")
SPDX_TAG = "SPDX-License-Identifier: MIT"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAK_NEEDLES = tuple(
    a + b
    for a, b in (
        ("/ho", "me/"), ("/Us", "ers/"), ("/ro", "ot/"), ("$HO", "ME"),
    )
)
FORBIDDEN_LEAN_PATTERNS = tuple(
    (re.compile(pat), code)
    for pat, code in (
        (r"\bsorry\b", "LEAN_SORRY"), (r"\badmit\b", "LEAN_ADMIT"), (r"(?<!\.)\baxiom\b", "LEAN_AXIOM_DECL"),
        (r"\bnative_decide\b", "LEAN_NATIVE_DECIDE"), (r"\bunsafe\b", "LEAN_UNSAFE"),
        (r"\bimplemented_by\b", "LEAN_IMPLEMENTED_BY"), (r"\bextern\b", "LEAN_EXTERN"), (r"\bopaque\b", "LEAN_OPAQUE"),
        (r"\bpartial\b", "LEAN_PARTIAL"), (r"\bmacro\b", "LEAN_MACRO"), (r"\belab\b", "LEAN_ELAB"),
        (r"\bset_option\b", "LEAN_SET_OPTION"), (r"\bcsimp\b", "LEAN_CSIMP"), (r"\bClassical\b", "LEAN_CLASSICAL"),
        (r"\bofReduceBool\b", "LEAN_OF_REDUCE_BOOL"), (r"\btrustCompiler\b", "LEAN_TRUST_COMPILER"),
        (r"\bimport\s+Mathlib\b", "LEAN_IMPORT_MATHLIB"), (r"\bimport\s+Lean\b", "LEAN_IMPORT_LEAN"),
    )
)
ALLOWED_IMPORTS = frozenset(
    {"ast", "collections", "fractions", "hashlib", "json", "os", "re", "shutil", "subprocess", "sys", "tempfile",
     "verify_boltzmann_hn_shield"}
)
NS_RE = re.compile(r"^\s*namespace\s+(\S+)\s*$")
END_RE = re.compile(r"^\s*end\s+(\S+)\s*$")
THEOREM_RE = re.compile(r"^\s*(private\s+|protected\s+)?theorem\s+([^\s:({\[]+)")
PRINT_AXIOMS_RE = re.compile(r"^#print axioms\s+(\S+)\s*$", re.MULTILINE)


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove nested block comments, line comments and string literals, keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = src[i]
        two = src[i:i + 2]
        if in_line:
            in_line = ch != "\n"
            out.append("\n" if ch == "\n" else "")
            i += 1
        elif depth > 0:
            step = 2 if two in ("/-", "-/") else 1
            depth += (two == "/-") - (two == "-/")
            out.append("\n" if ch == "\n" else "")
            i += step
        elif in_str:
            step = 2 if ch == "\\" else 1
            in_str = ch != '"'
            out.append("\n" if ch == "\n" else ("" if in_str else " "))
            i += step
        else:
            in_line = two == "--"
            depth = 1 if two == "/-" else 0
            in_str = ch == '"'
            opens = in_line or depth > 0
            out.append(" " if in_str else ("" if opens else ch))
            i += 2 if opens else 1
    return "".join(out)


def lean_static_findings(text: str) -> list[str]:
    code = strip_lean_comments_and_strings(text)
    return [code_name for pat, code_name in FORBIDDEN_LEAN_PATTERNS if pat.search(code)]


def public_theorems(lean_text: str) -> list[str]:
    """Fully qualified names of all non-private `theorem` declarations (namespace-aware)."""
    stack: list[str] = []
    names: list[str] = []
    for line in strip_lean_comments_and_strings(lean_text).splitlines():
        ns = NS_RE.match(line)
        end = END_RE.match(line)
        thm = THEOREM_RE.match(line)
        if ns:
            stack.extend(ns.group(1).split("."))
        elif end:
            stack = stack[: len(stack) - len(end.group(1).split("."))]
        elif thm and (thm.group(1) or "").strip() != "private":
            names.append(".".join(stack + [thm.group(2)]))
    return names


def verify_axioms_targets(text: str) -> list[str]:
    return PRINT_AXIOMS_RE.findall(text)


def leak_hits(text: str) -> list[str]:
    low = text.lower()
    return [n for n in LEAK_NEEDLES if n.lower() in low]


def ok_spdx_header(name: str, text: str) -> bool:
    return not name.endswith(SPDX_SUFFIXES) or SPDX_TAG in text[:600]


def ast_hygiene_metrics(source: str) -> dict[str, int]:
    nodes = list(ast.walk(ast.parse(source)))
    imported = [a.name for n in nodes if isinstance(n, ast.Import) for a in n.names]
    imported += [n.module or "" for n in nodes if isinstance(n, ast.ImportFrom)]
    return {
        "asserts": sum(1 for n in nodes if isinstance(n, ast.Assert)),
        "div_ops": sum(1 for n in nodes if isinstance(n, (ast.Div, ast.FloorDiv))),
        "float_consts": sum(1 for n in nodes if isinstance(n, ast.Constant) and type(n.value) is float),
        "complex_consts": sum(1 for n in nodes if isinstance(n, ast.Constant) and type(n.value) is complex),
        "disallowed_imports": sum(1 for m in imported if m.split(".")[0] not in ALLOWED_IMPORTS),
    }


def ok_zero_metrics(metrics: dict[str, int]) -> bool:
    return all(v == 0 for v in metrics.values())


def bundle_file_list(track_dir: str) -> list[str]:
    found: list[str] = []
    for root, dirs, files in os.walk(track_dir):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        found.extend(os.path.relpath(os.path.join(root, f), track_dir) for f in sorted(files))
    return sorted(found)


def read_text(track_dir: str, name: str) -> str:
    with open(os.path.join(track_dir, name), "rb") as fh:
        data = fh.read()
    require(ok_eq(data.count(b"\r"), 0), "ERR_CRLF", name)
    return data.decode("utf-8")


def run_bundle_audit(track_dir: str) -> dict[str, int]:
    files = bundle_file_list(track_dir)
    require(ok_set_eq(files, BUNDLE_FILES), "ERR_BUNDLE_FILES", f"{files}")
    require(ok_eq(read_text(track_dir, "lean-toolchain").strip(), EXPECTED_TOOLCHAIN), "ERR_TOOLCHAIN")
    manifest = json.loads(read_text(track_dir, "lake-manifest.json"))
    require(ok_eq(manifest.get("packages"), []), "ERR_NONEMPTY_PACKAGES")
    texts = {name: read_text(track_dir, name) for name in files}
    for name in files:
        require(ok_spdx_header(name, texts[name]), "ERR_SPDX_HEADER", name)
        require(ok_empty(leak_hits(texts[name])), "ERR_LEAK", f"{name}: {leak_hits(texts[name])}")
    for name in (*LEAN_MODULES, VERIFY_AXIOMS_FILE):
        require(ok_empty(lean_static_findings(texts[name])), "ERR_LEAN_FORBIDDEN", f"{name}: {lean_static_findings(texts[name])}")
    static = [t for name in LEAN_MODULES for t in public_theorems(texts[name])]
    targets = verify_axioms_targets(texts[VERIFY_AXIOMS_FILE])
    require(ok_no_duplicates(static), "ERR_DUP_THEOREM_NAME")
    require(ok_no_duplicates(targets), "ERR_DUP_AXIOM_TARGET")
    require(ok_set_eq(static, targets), "ERR_AXIOM_COVERAGE", f"{sorted(set(static) ^ set(targets))}")
    require(ok_at_least(len(targets), 1), "ERR_NO_AXIOM_TARGETS")
    for name in PY_FILES:
        metrics = ast_hygiene_metrics(texts[name])
        require(ok_zero_metrics(metrics), "ERR_AST_HYGIENE", f"{name}: {metrics}")
    return {"bundle_files": len(files), "public_theorems": len(static), "axiom_targets": len(targets)}


# ============================================================
# Live Lean checks and receipt manifest (run from main only)
# ============================================================

AXIOM_LINE_RE = re.compile(r"'(\S+)'\s+depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOM_LINE_RE = re.compile(r"'(\S+)'\s+does not depend on any axioms")
WARNING_RE = re.compile(r"(^|\s)warning:", re.MULTILINE)
RECEIPT_ROW_RE = re.compile(r"^\| `([^`]+)` \| `([0-9a-f]{64})` \|", re.MULTILINE)


def parse_axiom_output(out: str) -> dict[str, list[str]]:
    found = {name: [a.strip() for a in axs.split(",") if a.strip()] for name, axs in AXIOM_LINE_RE.findall(out)}
    found.update({name: [] for name in NO_AXIOM_LINE_RE.findall(out)})
    return found


def ok_no_warnings(out: str) -> bool:
    return WARNING_RE.search(out) is None


def check_lake_build(returncode: int, out: str) -> bool:
    require(ok_eq(returncode, 0), "ERR_LAKE_BUILD_RC", out[-2000:])
    require(ok_no_warnings(out), "ERR_LAKE_BUILD_WARNING", out[-2000:])
    return True


def check_axiom_audit(returncode: int, out: str, expected: list[str]) -> int:
    require(ok_eq(returncode, 0), "ERR_LIVE_LEAN_RC", out[-2000:])
    found = parse_axiom_output(out)
    require(ok_set_eq(found, expected), "ERR_AXIOM_SET_MISMATCH", f"{sorted(set(found) ^ set(expected))}")
    for name in sorted(found):
        require(ok_tier0(classify_profile(found[name])), "ERR_FORBIDDEN_AXIOM_LIVE", f"{name}: {found[name]}")
    return len(found)


def sha256_file(path: str) -> str:
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def check_receipt_manifest(track_dir: str) -> int:
    rows = dict(RECEIPT_ROW_RE.findall(read_text(track_dir, RECEIPT_FILE)))
    expected = [f for f in BUNDLE_FILES if f != RECEIPT_FILE]
    require(ok_set_eq(rows, expected), "ERR_RECEIPT_MANIFEST_FILES", f"{sorted(set(rows) ^ set(expected))}")
    for name in expected:
        require(ok_eq(sha256_file(os.path.join(track_dir, name)), rows[name]), "ERR_RECEIPT_SHA256", name)
    return len(expected)


def run_live_lean_audit(track_dir: str) -> dict[str, int]:
    build = subprocess.run(["lake", "build"], cwd=track_dir, capture_output=True, text=True, timeout=1800, check=False)
    check_lake_build(build.returncode, build.stdout + build.stderr)
    expected = verify_axioms_targets(read_text(track_dir, VERIFY_AXIOMS_FILE))
    proc = subprocess.run(["lake", "env", "lean", VERIFY_AXIOMS_FILE], cwd=track_dir, capture_output=True,
                          text=True, timeout=1800, check=False)
    return {"live_theorems_tier0": check_axiom_audit(proc.returncode, proc.stdout + proc.stderr, expected)}


def main() -> int:
    track_dir = os.path.dirname(os.path.abspath(__file__))
    summary = {
        "status": "PASS",
        **run_suite_part_a(),
        **run_suite_part_b(),
        **run_suite_part_c(),
        **run_r5_must_fail_suite(),
        **run_bundle_audit(track_dir),
        **run_live_lean_audit(track_dir),
        "receipt_manifest_files": check_receipt_manifest(track_dir),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
