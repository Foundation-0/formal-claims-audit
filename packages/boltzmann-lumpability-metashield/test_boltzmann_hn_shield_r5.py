#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""SPDX-License-Identifier: MIT

R5 test suite for verify_boltzmann_hn_shield.py (run: python3 -I -B test_boltzmann_hn_shield_r5.py).

1. Direct tests of every refusal guard and `ok_*` predicate, with genuinely failing inputs and
   tight boundary cases.
2. Gate injection: every `require(ok_*(...))` call site inside each suite and exported checker is
   inverted one at a time and the call must raise `VerificationFailure`. The expected gated call
   sites are pinned in `GATE_MANIFEST`, so a deleted or neutralised gate is detected as well.
3. Fixture tests for the bundle audit (file set, SPDX, leaks, Lean static scan, theorem coverage,
   AST self-scan), the theorem / axiom-output parsers, the live-Lean result checkers and the
   receipt manifest checker.

No bare asserts, no float or complex literals, no division operator.
"""

from collections import Counter
from fractions import Fraction
import json
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import verify_boltzmann_hn_shield as V  # noqa: E402

q = V.q


class TestFailure(RuntimeError):
    pass


def expect(cond, msg):
    if not cond:
        raise TestFailure(msg)


def expect_refusal(code, fn, *args):
    """fn(*args) must raise VerificationFailure with exactly `code`."""
    try:
        fn(*args)
    except V.VerificationFailure as exc:
        expect(exc.code == code, f"{getattr(fn, '__name__', fn)}: expected {code}, got {exc.code} ({exc.message})")
        return
    raise TestFailure(f"{getattr(fn, '__name__', fn)} did not refuse with {code}")


# -----------------------------------------------------------------------------
# 1. Primitives
# -----------------------------------------------------------------------------

def test_primitives():
    V.require(True, "X")
    expect_refusal("X", V.require, False, "X")
    exc = V.VerificationFailure("CODE", "msg")
    expect(exc.code == "CODE" and exc.message == "msg" and str(exc) == "[CODE] msg", "failure fields")
    expect(q(1, 2) == Fraction(1, 2) and q(3) == Fraction(3), "q values")
    for bad in ((True,), (1, True), (1, 0), (1, -2), ("1",), (1, "2")):
        expect_refusal("ERR_INVALID_Q", q, *bad)
    expect(V.q_div(q(1, 2), q(3, 4)) == q(2, 3), "q_div value")
    expect(V.q_div(q(-1, 2), q(-1, 3)) == q(3, 2), "q_div signs")
    expect(V.q_div(q(0), q(5)) == q(0), "q_div zero numerator")
    expect_refusal("ERR_ZERO_DIV", V.q_div, q(1), q(0))
    expect(V.ok_refuses("X", V.require, False, "X"), "ok_refuses right code")
    expect(not V.ok_refuses("Y", V.require, False, "X"), "ok_refuses wrong code")
    expect(not V.ok_refuses("X", V.require, True, "X"), "ok_refuses no raise")
    expect(V.ok_accepts(V.require, True, "X"), "ok_accepts pass")
    expect(not V.ok_accepts(V.require, False, "X"), "ok_accepts refusal")
    expect(V.ok_eq([1], [1]) and not V.ok_eq(1, 2), "ok_eq")
    expect(V.ok_lt(1, 2) and not V.ok_lt(2, 2), "ok_lt boundary")
    expect(V.ok_at_least(3, 3) and not V.ok_at_least(2, 3), "ok_at_least boundary")
    expect(V.ok_empty([]) and not V.ok_empty([0]), "ok_empty")
    expect(V.ok_set_eq([1, 2], {2, 1}) and not V.ok_set_eq([1], [1, 2]), "ok_set_eq")
    expect(V.ok_no_duplicates([1, 2]) and not V.ok_no_duplicates([1, 1]), "ok_no_duplicates")
    expect(V.ok_nonneg(0) and not V.ok_nonneg(-1), "ok_nonneg boundary")


# -----------------------------------------------------------------------------
# 2. Part A guards
# -----------------------------------------------------------------------------

def test_part_a_guards():
    eye = V.mat_id(2)
    expect(V.ok_markov_kernel(eye), "identity is Markov")
    expect(not V.ok_markov_kernel([]), "empty kernel refused")
    expect(not V.ok_markov_kernel([[q(1)], [q(0), q(1)]]), "ragged kernel refused")
    expect(not V.ok_markov_kernel([[q(2), q(-1)], [q(0), q(1)]]), "negative entry refused")
    expect(not V.ok_markov_kernel([[q(1, 2), q(1, 3)], [q(0), q(1)]]), "row sum refused")
    expect(V.ok_prob_dist([q(1, 2), q(1, 2)]) and not V.ok_prob_dist([q(3, 2), q(-1, 2)]), "prob dist")
    expect(not V.ok_prob_dist([q(1, 2), q(1, 3)]), "prob dist sum")
    p2 = [[q(1, 2), q(1, 2)], [q(1, 4), q(3, 4)]]
    expect(V.ok_detailed_balance(p2, [q(1, 3), q(2, 3)]), "detailed balance ok")
    expect(not V.ok_detailed_balance(p2, [q(1, 2), q(1, 2)]), "detailed balance violated")
    expect(not V.ok_detailed_balance(p2, [q(1)]), "detailed balance length")
    expect(not V.ok_detailed_balance(eye, [q(3, 2), q(-1, 2)]), "detailed balance negative weight")
    expect(V.ok_intertwines(eye, [0, 0], [[q(1)]]), "trivial intertwiner")
    expect(not V.ok_intertwines(V.P3_WITNESS, [0, 0, 1], V.PBAR3_WITNESS), "witness intertwiner fails")
    expect_refusal("ERR_INTERTWINER_MISMATCH", V.check_intertwiner, V.P3_WITNESS, [0, 0, 1], V.PBAR3_WITNESS)
    V.check_intertwiner(eye, [0, 0], [[q(1)]])
    expect(V.eval_poly([q(1), q(2), q(3)], q(2)) == q(17), "eval_poly")
    expect(V.eval_poly([], q(5)) == q(0), "eval_poly empty")
    expect(V.mat_pow(p2, 0) == eye and V.mat_pow(p2, 1) == p2, "mat_pow")
    expect(V.vec_mat_mul([q(1), q(0)], p2) == p2[0], "vec_mat_mul")
    expect(V.part_mat([0, 1, 0], 2) == [[q(1), q(0)], [q(0), q(1)], [q(1), q(0)]], "part_mat")
    expect(V.ok_poly_len_bound([[[q(1), q(2)]]], 1) and not V.ok_poly_len_bound([[[q(1), q(2), q(3)]]], 1), "len bound")
    expect(V.ok_enough_samples([q(1), q(2), q(3)], 1) and not V.ok_enough_samples([q(1), q(2)], 1), "sample bound")
    sharp = V.SHARP_EDGE_POLYS
    expect(V.ok_lumpable_at(sharp, [0, 0, 1], 2, q(1, 2)), "sharp lumpable at 1/2")
    expect(V.ok_lumpable_at(sharp, [0, 0, 1], 2, q(1, 3)), "sharp lumpable at 1/3")
    expect(not V.ok_lumpable_at(sharp, [0, 0, 1], 2, q(2, 3)), "sharp not lumpable at 2/3")
    cert = V.check_boltzmann_all_beta_certificate
    expect_refusal("ERR_POLY_DEG_BOUND", cert, sharp, [0, 0, 1], 2, 0, [q(1)], [])
    expect_refusal("ERR_DUP_SAMPLE_QS", cert, sharp, [0, 0, 1], 2, 1, [q(1, 2), q(1, 2), q(1, 3)], [])
    expect_refusal("ERR_INSUFFICIENT_TEMPERATURES", cert, sharp, [0, 0, 1], 2, 1, [q(1, 2), q(1, 3)], [q(2, 3)])
    expect_refusal("ERR_SAMPLE_Q_NOT_LUMPABLE", cert, sharp, [0, 0, 1], 2, 1, [q(1, 2), q(1, 3), q(2, 3)], [])
    const = [[[q(1)], [q(1)]], [[q(2)], [q(2)]]]
    expect(cert(const, [0, 1], 2, 0, [q(1)], [q(2), q(3)]) == 2, "constant graph certificate")
    expect_refusal("ERR_ZERO_DIV", V.boltzmann_kernel, [[[q(0)]]], q(1))
    expect(V.boltzmann_kernel(const, q(1)) == [[q(1, 2), q(1, 2)], [q(1, 2), q(1, 2)]], "boltzmann kernel")


# -----------------------------------------------------------------------------
# 3. Part B guards
# -----------------------------------------------------------------------------

def test_part_b_hn_guards():
    r, d = [0, 1, 2], [0, 3, 4]
    expect(V.cross_slope_cmp(r, d, 1, 2, 0, 1) == -1, "slope cmp lt")
    expect(V.cross_slope_cmp(r, d, 0, 1, 1, 2) == 1, "slope cmp gt")
    expect(V.cross_slope_cmp(r, d, 0, 1, 0, 1) == 0, "slope cmp eq")
    expect(V.hn_greedy(r, d) == [0, 1, 2] and V.hn_andrew_upper_hull(r, d) == [0, 1, 2], "concave chain")
    expect(V.hn_greedy([0, 1, 2], [0, 2, 4]) == [0, 2], "collinear collapses (largest tie-break)")
    expect(V.hn_andrew_upper_hull([0, 1, 2], [0, 2, 4]) == [0, 2], "collinear collapses (hull)")
    expect(V.hn_greedy([0], [0]) == [0], "single vertex")
    expect(V.ok_profile_shape([0], [0]) and not V.ok_profile_shape([0, 1], [0]) and not V.ok_profile_shape([], []),
           "profile shape")
    expect(V.ok_rank_strict([0, 1]) and not V.ok_rank_strict([0, 0]), "rank strict")
    expect(V.ok_hn_endpoints([0, 2], 2) and not V.ok_hn_endpoints([1, 2], 2) and not V.ok_hn_endpoints([0, 1], 2)
           and not V.ok_hn_endpoints([], 0), "endpoints")
    expect(V.ok_strictly_increasing([0, 1]) and not V.ok_strictly_increasing([0, 0]), "strictly increasing")
    expect(V.ok_slopes_strict_dec(r, d, [0, 1, 2]), "slopes dec")
    expect(not V.ok_slopes_strict_dec([0, 1, 2], [0, 2, 4], [0, 1, 2]), "equal slopes refused")
    expect(V.ok_semistable([0, 1, 2], [0, 2, 4], [0, 2]), "collinear interior semistable")
    expect(not V.ok_semistable(r, d, [0, 2]), "interior point above refused")
    expect(V._segment_gap(r, d, 0, 2, 1) == -2, "segment gap value")
    expect(V.ok_global_envelope(r, d, [0, 1, 2]) and not V.ok_global_envelope([0, 1, 2], [0, 1, 4], [0, 1, 2]),
           "global envelope")
    expect(V.ok_strict_outside(r, d, [0, 1, 2]), "strict outside ok")
    expect(not V.ok_strict_outside([0, 1, 2], [0, 2, 4], [0, 1, 2]), "collinear outside refused")
    expect(V.ok_subchain_strict_domination(r, d, [0, 1, 2]), "subchain dom ok")
    expect(not V.ok_subchain_strict_domination([0, 1, 2], [0, 2, 4], [0, 1, 2]), "subchain dom tight refused")
    chk = V.verify_hn_filtration
    expect(chk(r, d, [0, 1, 2]) == 3, "valid filtration")
    expect_refusal("ERR_PROFILE_LEN", chk, [0, 1], [0], [0, 1])
    expect_refusal("ERR_RANK_NOT_MONO", chk, [0, 0], [0, 1], [0, 1])
    expect_refusal("ERR_HN_ENDPOINTS", chk, [0, 1], [0, 1], [1])
    expect_refusal("ERR_HN_NOT_INC", chk, [0, 1, 2], [0, 3, 4], [0, 0, 2])
    expect_refusal("ERR_HN_SLOPE_NOT_STRICT_DEC", chk, [0, 1, 2], [0, 2, 4], [0, 1, 2])
    expect_refusal("ERR_HN_SEMISTABILITY_VIOLATED", chk, r, d, [0, 2])
    profiles = V.hn_profiles()
    expect(len(profiles) == 40 and profiles[:8] == V.HN_PROFILES_FIXED, "profile family")
    expect(V.lcg_next(0) == 12345, "lcg")


def test_part_b_polymatroid_guards():
    ranks = V.coverage_ranks(V.FIB_ROWS)
    expect(len(ranks) == 64 and ranks[0] == 0 and ranks[63] == 9, "coverage table")
    expect(V.coverage_ranks(((0, 1), (1, 2))) == [0, 2, 2, 3], "small coverage table")
    expect(V.ok_rank_table([0]) and V.ok_rank_table([0, 1]) and not V.ok_rank_table([0, 1, 1]), "rank table size")
    expect(not V.ok_rank_table([]) and not V.ok_rank_table([0, Fraction(1)]), "rank table types")
    expect(V.ok_normalized([0, 1]) and not V.ok_normalized([1, 1]), "normalized")
    expect(V.ok_monotone([0, 1, 1, 1]) and not V.ok_monotone([0, 1, 1, 0]), "monotone")
    expect(V.ok_submodular([0, 1, 1, 2]) and not V.ok_submodular([0, 1, 1, 3]), "submodular boundary")
    expect(V.check_polymatroid(ranks) == 64, "witness polymatroid")
    expect_refusal("ERR_RANK_TABLE", V.check_polymatroid, [0, 1, 1])
    expect_refusal("ERR_NOT_NORMALIZED", V.check_polymatroid, [1, 1])
    expect_refusal("ERR_NOT_MONOTONE", V.check_polymatroid, [0, 1, 1, 0])
    expect_refusal("ERR_NOT_SUBMODULAR", V.check_polymatroid, [0, 1, 1, 3])
    X, Y, Z, U, W, S = V.FIB_X, V.FIB_Y, V.FIB_Z, V.FIB_U, V.FIB_V, V.FIB_S
    expect(V.cond_mutual_info(ranks, Z, U | W, S) == 1, "witness defect")
    expect(V.cond_mutual_info([0, 1, 1, 2], 1, 2, 0) == 0, "independent cmi")
    expect(V.ruzsa_dist(ranks, X, Y, Z) == q(3), "d(X,Y;Z)")
    expect(V.ruzsa_dist(ranks, U, W, S) == q(1, 2), "d(U,V;S)")
    expect(V.cond_ruzsa_dist(ranks, X, U, Y, W, Z) == q(3, 2), "conditional distance")
    expect(ranks[X | Y] == 6 and V.joint_ruzsa_dist(ranks, X, Y) == q(3), "joint distance")
    expect(V.ok_fibring_hypotheses(ranks, X, Y, Z, U, W, S), "witness hypotheses")
    expect(V.ok_fibring_identity(ranks, X, Y, Z, U, W, S), "witness identity")
    expect(V.ok_fibring_drop(ranks, X, Y, Z, U, W, S), "witness drop")
    expect(V.ok_joint_fibring(ranks, X, Y, U, W), "joint special case")
    # Each determinacy hypothesis is checked individually.
    for rows in (((0,), (1,), (0, 1), (2,), (1,), (0,)),      # U not in X
                 ((0,), (1,), (0, 1), (0,), (2,), (0,)),      # V not in Y
                 ((0,), (1,), (1,), (0,), (1,), (0,)),        # S not in Z
                 ((0,), (1,), (0, 2), (0,), (1,), (2,))):     # S not in U u V
        expect(not V.ok_fibring_hypotheses(V.coverage_ranks(rows), X, Y, Z, U, W, S), f"hypothesis {rows}")
    expect_refusal("ERR_FIBRING_HYPOTHESIS", V.check_fibring, V.coverage_ranks(((0,), (1,), (0, 1), (2,), (1,), (0,))),
                   X, Y, Z, U, W, S)
    expect_refusal("ERR_NOT_SUBMODULAR", V.check_fibring, [bin(a).count("1") ** 2 for a in range(64)], X, Y, Z, U, W, S)
    # Zero-defect configuration: the drop holds with equality (boundary of `<=`).
    flat = V.coverage_ranks(((0,), (1,), (0, 1), (0,), (1,), (0, 1)))
    expect(V.check_fibring(flat, X, Y, Z, U, W, S) == 0, "zero defect")
    expect(V.ruzsa_dist(flat, U, W, S) + V.cond_ruzsa_dist(flat, X, U, Y, W, Z) == V.ruzsa_dist(flat, X, Y, Z), "equality")
    expect(not V.ok_fibring_drop(V.coverage_ranks(((0, 1, 2), (3,), (4,), (0,), (3,), (4,))), X, Y, Z, U, W, S),
           "drop fails without hypotheses")
    rows, seed = V.random_fibring_rows(7, 10)
    expect(V.ok_fibring_hypotheses(V.coverage_ranks(rows), X, Y, Z, U, W, S) and seed != 7, "random rows")
    expect(V.random_fibring_rows(7, 10) == (rows, seed), "random rows deterministic")


# -----------------------------------------------------------------------------
# 4. Part C guards
# -----------------------------------------------------------------------------

GOOD_DECL = ("A.ctorIdx._impl", True, False, "compilerCtorIdx", "A")


def test_part_c_classifier():
    expect(V.classify_axiom("propext") == "Tier0_PureInit" and V.classify_axiom("Quot.sound") == "Tier0_PureInit",
           "tier0 axioms")
    expect(V.classify_axiom("Classical.choice") == "Tier1_Classical", "tier1 axiom")
    expect(V.classify_axiom("sorryAx") == "Rejected_Unsound" and V.classify_axiom("x") == "Rejected_Unsound", "rejected")
    expect(V.tier_join("Tier0_PureInit", "Tier1_Classical") == "Tier1_Classical", "join 0 1")
    expect(V.tier_join("Rejected_Unsound", "Tier1_Classical") == "Rejected_Unsound", "join 2 1")
    expect(V.tier_join("Tier1_Classical", "Tier1_Classical") == "Tier1_Classical", "join idem")
    expect(V.classify_profile([]) == "Tier0_PureInit", "empty profile")
    expect(V.ok_tier0("Tier0_PureInit") and not V.ok_tier0("Tier1_Classical"), "ok_tier0")
    expect(V.require_tier0_pure_init([]) == "Tier0_PureInit", "tier0 gate empty")
    expect(V.require_tier0_pure_init(["propext", "Quot.sound"]) == "Tier0_PureInit", "tier0 gate")
    expect_refusal("ERR_TIER_Tier1_Classical", V.require_tier0_pure_init, ["Classical.choice"])
    expect_refusal("ERR_TIER_Rejected_Unsound", V.require_tier0_pure_init, ["Lean.trustCompiler", "Classical.choice"])
    expect(V.is_decl_safe("f", False, False, "none"), "plain decl")
    expect(not V.is_decl_safe("f", False, True, "none"), "unsafe plain decl")
    expect(V.is_decl_safe(*GOOD_DECL), "ctorIdx decl")
    expect(not V.is_decl_safe("A.ctorIdx._impl", True, False, "compilerCtorIdx", ""), "empty tag")
    expect(not V.is_decl_safe("B.ctorIdx._impl", True, False, "compilerCtorIdx", "A"), "name mismatch")
    expect(not V.is_decl_safe("A.ctorIdx._impl", False, False, "compilerCtorIdx", "A"), "not compiler generated")
    expect(not V.is_decl_safe("A.ctorIdx._impl", True, False, "userImplementedBy", "A"), "implemented_by")
    expect(V.ok_decl_safe(GOOD_DECL) and not V.ok_decl_safe(("f", False, True, "none", "")), "ok_decl_safe")
    expect(V.require_decl_safe(GOOD_DECL), "decl gate pass")
    expect_refusal("ERR_UNSAFE_DECL_ESCAPE", V.require_decl_safe, ("e", False, False, "externStub", "c"))
    expect(V.classify_audit(["propext"], [GOOD_DECL]) == "Tier0_PureInit", "audit ok")
    expect(V.classify_audit(["propext"], [("f", False, True, "none", "")]) == "Rejected_Unsound", "audit unsafe")
    expect(V.classify_audit(["Classical.choice"], []) == "Tier1_Classical", "audit tier1")


def test_part_c_non_vacuity():
    env = {0: True, 1: False}
    a0, a1 = ("atom", 0), ("atom", 1)
    expect(V.eval_prop(("tt",), env) and not V.eval_prop(("ff",), env), "constants")
    expect(V.eval_prop(a0, env) and not V.eval_prop(a1, env) and not V.eval_prop(("atom", 9), env), "atoms")
    expect(V.eval_prop(("not", a1), env) and not V.eval_prop(("not", a0), env), "not")
    expect(not V.eval_prop(("and", a0, a1), env) and V.eval_prop(("and", a0, a0), env), "and")
    expect(V.eval_prop(("or", a1, a0), env) and not V.eval_prop(("or", a1, a1), env), "or")
    expect(not V.eval_prop(("imp", a0, a1), env) and V.eval_prop(("imp", a1, a1), env), "imp")
    expect_refusal("ERR_BAD_EXPR", V.eval_prop, ("xor", a0, a1), env)
    expect(V.ok_not_self_assuming([a0], a1) and not V.ok_not_self_assuming([a0], a0), "R4 predicate")
    expect(V.ok_no_false_premise([a0]) and not V.ok_no_false_premise([("ff",)]), "R5 predicate")
    expect(V.ok_not_tt_goal(a0) and not V.ok_not_tt_goal(("tt",)), "R7 predicate")
    expect(V.ok_hyps_satisfied([a0], env) and not V.ok_hyps_satisfied([a0, a1], env), "witness predicate")
    chk = V.check_non_vacuous_stmt
    expect(chk([a0], a1, env), "accepted")
    expect_refusal("ERR_SELF_ASSUMPTION_R4", chk, [a0], a0, env)
    expect_refusal("ERR_VACUOUS_FALSE_PREMISE", chk, [("ff",)], a1, env)
    expect_refusal("ERR_DUP_PREMISE_R6", chk, [a0, a1, a0], ("atom", 2), {0: True, 1: True})
    expect_refusal("ERR_TAUTOLOGY_GOAL_R7", chk, [a0], ("tt",), env)
    expect_refusal("ERR_VACUOUS_UNSAT_HYPS", chk, [a0, a1], ("atom", 2), env)


def _variant(**changes):
    pkt = V.valid_verdict_packet()
    pkt.update(changes)
    return json.dumps(pkt)


def _without(key):
    pkt = V.valid_verdict_packet()
    del pkt[key]
    return json.dumps(pkt)


def test_part_c_schema():
    pid = "polymatroid-fibring-drop"
    val = V.validate_fca_verdict_json
    expect(val(_variant(), pid) == "faithful", "positive packet")
    expect(val(json.dumps(V.unbuilt_verdict_packet()), "unbuilt-claim") == "does not build", "unbuilt packet")
    expect(val(_variant(verdict="weaker"), pid) == "weaker", "weaker verdict accepted")
    expect(val(_variant(source_repo=None, claim_link=None, command=None), pid) == "faithful", "nullable text")
    good_tool = V.valid_verdict_packet()["tool"]
    good_lab = V.valid_verdict_packet()["lab_statement"]
    cases = [
        ("ERR_JSON_PARSE", "{", pid),
        ("ERR_JSON_DUP_KEY", V._dup_key_packet(), pid),
        ("ERR_JSON_NONSTD_CONST", V._nan_packet(), pid),
        ("ERR_JSON_NONSTD_CONST", _variant().replace('"faithful"', "Infinity"), pid),
        ("ERR_SCHEMA_NOT_OBJ", "[]", pid),
        ("ERR_SCHEMA_MISSING_FIELD", _without("claim"), pid),
        ("ERR_SCHEMA_UNKNOWN_KEY", _variant(extra=1), pid),
        ("ERR_SCHEMA_ID", _variant(), "other-id"),
        ("ERR_SCHEMA_ID", _variant(id=""), ""),
        ("ERR_SCHEMA_ID", _variant(id=7), pid),
        ("ERR_SCHEMA_COMMIT", _variant(source_commit="0" * 39), pid),
        ("ERR_SCHEMA_COMMIT", _variant(source_commit="g" * 40), pid),
        ("ERR_SCHEMA_COMMIT", _variant(source_commit=None), pid),
        ("ERR_SCHEMA_VERDICT", _variant(verdict="great"), pid),
        ("ERR_SCHEMA_VERDICT", _variant(verdict=1), pid),
        ("ERR_SCHEMA_TEXT", _variant(claim=5), pid),
        ("ERR_SCHEMA_OBJ", _variant(tool="lean"), pid),
        ("ERR_SCHEMA_SUBFIELD", _variant(tool={"name": "lean", "lean_version": None}), pid),
        ("ERR_SCHEMA_SUB_UNKNOWN_KEY", V._nested_extra_key_packet(), pid),
        ("ERR_SCHEMA_SUB_UNKNOWN_KEY", _variant(lab_statement=dict(good_lab, extra=None)), pid),
        ("ERR_SCHEMA_SUBTEXT", _variant(tool=dict(good_tool, name=3)), pid),
        ("ERR_SCHEMA_AXIOMS", _variant(axioms="propext"), pid),
        ("ERR_SCHEMA_AXIOMS", _variant(axioms=[1]), pid),
        ("ERR_SCHEMA_BUILT_AXIOMS", _variant(axioms=None), pid),
        ("ERR_SCHEMA_BUILT_REVIEWER", _variant(reviewer=None), pid),
        ("ERR_SCHEMA_BUILT_REVIEWER", _variant(reviewer="  "), pid),
        ("ERR_SCHEMA_BUILT_LAB", _variant(lab_statement=None), pid),
        ("ERR_SCHEMA_BUILT_INDEPENDENT", _variant(independent_statement=None), pid),
        ("ERR_SCHEMA_BUILT_TOOL_VERSION", _variant(tool=None), pid),
        ("ERR_SCHEMA_BUILT_TOOL_VERSION", _variant(tool=dict(good_tool, version="pending")), pid),
        ("ERR_SCHEMA_BUILT_TOOL_VERSION", _variant(tool=dict(good_tool, version="NOT-RUN")), pid),
        ("ERR_SCHEMA_BUILT_TOOL_VERSION", _variant(tool=dict(good_tool, version=None)), pid),
        ("ERR_SCHEMA_BUILT_AXIOMS", _variant(verdict="different", axioms=None), pid),
    ]
    for code, raw, eid in cases:
        expect_refusal(code, val, raw, eid)
    expect(V.ok_final_tool_version(good_tool) and not V.ok_final_tool_version({"version": " "}), "tool version")
    expect(V.ok_built_requirement("does not build", False) and V.ok_built_requirement("faithful", True), "built ok")
    expect(not V.ok_built_requirement("faithful", False), "built refused")
    expect(V.ok_nonempty_text("a") and not V.ok_nonempty_text("") and not V.ok_nonempty_text(None), "nonempty text")
    expect(V.ok_commit("A" * 40) and not V.ok_commit(1), "commit predicate")
    expect(V.ok_axioms_field(None) and V.ok_axioms_field([]) and not V.ok_axioms_field(["a", None]), "axioms predicate")
    expect(V.ok_obj_or_null(None) and not V.ok_obj_or_null([]), "object predicate")
    expect(V.ok_has_keys({"a": 1}, ["a"]) and not V.ok_has_keys({}, ["a"]), "has keys")
    expect(V.ok_only_keys({"a": 1}, ["a", "b"]) and not V.ok_only_keys({"c": 1}, ["a"]), "only keys")
    expect(V.ok_is_dict({}) and not V.ok_is_dict([]), "is dict")
    expect(V._unique_json_pairs([("a", 1), ("b", 2)]) == {"a": 1, "b": 2}, "unique pairs")
    expect_refusal("ERR_JSON_DUP_KEY", V._unique_json_pairs, [("a", 1), ("a", 2)])
    expect_refusal("ERR_JSON_NONSTD_CONST", V._reject_json_const, "NaN")


# -----------------------------------------------------------------------------
# 5. Lean text processing and AST hygiene
# -----------------------------------------------------------------------------

LEAN_TRIGGERS = {
    "LEAN_SORRY": "theorem t : True := by sor" + "ry",
    "LEAN_ADMIT": "by adm" + "it",
    "LEAN_AXIOM_DECL": "axi" + "om bad : False",
    "LEAN_NATIVE_DECIDE": "by native_" + "decide",
    "LEAN_UNSAFE": "uns" + "afe def f := 1",
    "LEAN_IMPLEMENTED_BY": "@[implemented_" + "by g] def f := 1",
    "LEAN_EXTERN": "@[ext" + "ern \"c\"] def f := 1",
    "LEAN_OPAQUE": "opa" + "que c : Nat",
    "LEAN_PARTIAL": "part" + "ial def f := 1",
    "LEAN_MACRO": "mac" + "ro \"x\" : term => `(1)",
    "LEAN_ELAB": "el" + "ab \"x\" : term => pure default",
    "LEAN_SET_OPTION": "set_" + "option maxHeartbeats 0",
    "LEAN_CSIMP": "@[cs" + "imp] theorem t : f = g := rfl",
    "LEAN_CLASSICAL": "open Class" + "ical",
    "LEAN_OF_REDUCE_BOOL": "Lean.ofReduce" + "Bool",
    "LEAN_TRUST_COMPILER": "Lean.trustComp" + "iler",
    "LEAN_IMPORT_MATHLIB": "import Math" + "lib",
    "LEAN_IMPORT_LEAN": "import Le" + "an",
}


def test_lean_text_processing():
    strip = V.strip_lean_comments_and_strings
    expect(strip("a /- x\ny -/ b -- c\nd") == "a \n b \nd", "comments stripped, newlines kept")
    expect(strip("x /- a /- b -/ c -/ y") == "x  y", "nested block comment")
    expect(strip('p "s -- x" q') == "p    q", "string stripped")
    expect(strip('"a\\"b" c') == "   c", "escaped quote")
    expect(strip("/-- doc -/ theorem t") == " theorem t", "doc comment")
    for code, snippet in LEAN_TRIGGERS.items():
        expect(V.lean_static_findings(snippet) == [code], f"{code}: {V.lean_static_findings(snippet)}")
        expect(V.lean_static_findings("-- " + snippet) == [], f"{code} in comment ignored")
    expect(V.lean_static_findings('def s := "' + LEAN_TRIGGERS["LEAN_SORRY"] + '"') == [], "string ignored")
    expect(V.lean_static_findings("#print axioms Foo.bar") == [], "print axioms allowed")
    expect(V.lean_static_findings("x.axi" + "om") == [], "qualified field allowed")
    expect(V.lean_static_findings("theorem isUnsafe_false : Tier1_Classical = x := rfl") == [], "word boundaries")
    fixture = "\n".join([
        "namespace A",
        "theorem t1 : True := trivial",
        "private theorem p : True := trivial",
        "protected theorem t2 : True := trivial",
        "namespace B.C",
        "theorem t3 : True := trivial",
        "end B.C",
        "theorem D.t4 {n : Nat} : True := trivial",
        "end A",
        "theorem top : True := trivial",
        "-- theorem commented : True",
        "/- theorem blockc : True -/",
        "  theorem indented (x : Nat) : True := trivial",
    ])
    expect(V.public_theorems(fixture) == ["A.t1", "A.t2", "A.B.C.t3", "A.D.t4", "top", "indented"],
           f"theorem parser: {V.public_theorems(fixture)}")
    expect(V.verify_axioms_targets("#print axioms A.b\n-- #print axioms C\n#print axioms D.e \n") == ["A.b", "D.e"],
           "print axioms parser")
    for needle in V.LEAK_NEEDLES:
        expect(V.leak_hits("x " + needle.upper() + " y") == [needle], f"leak needle {needle}")
    expect(V.leak_hits("clean text") == [], "no leaks")
    tag = V.SPDX_TAG
    expect(V.ok_spdx_header("a.lean", "-- " + tag) and not V.ok_spdx_header("a.lean", "x"), "spdx lean")
    expect(V.ok_spdx_header("LICENSE", "x") and V.ok_spdx_header("lean-toolchain", ""), "spdx exempt")
    expect(V.ok_spdx_header("a.md", " " * 570 + tag) and not V.ok_spdx_header("a.md", " " * 580 + tag), "spdx window")
    m = V.ast_hygiene_metrics
    expect(m("x = 1\n") == {"asserts": 0, "div_ops": 0, "float_consts": 0, "complex_consts": 0, "disallowed_imports": 0},
           "clean metrics")
    expect(m("assert x\n")["asserts"] == 1, "assert counted")
    expect(m("y = a " + chr(47) + " b\n")["div_ops"] == 1, "div counted")
    expect(m("y = a " + chr(47) * 2 + " b\n")["div_ops"] == 1, "floordiv counted")
    expect(m("y = 1" + ".5\n")["float_consts"] == 1, "float counted")
    expect(m("y = 2" + "j\n")["complex_consts"] == 1, "complex counted")
    expect(m("import ma" + "th\nfrom os import path\nimport json\n")["disallowed_imports"] == 1, "import counted")
    expect(m("from . import x\n")["disallowed_imports"] == 1, "relative import counted")
    expect(V.ok_zero_metrics({"a": 0}) and not V.ok_zero_metrics({"a": 0, "b": 1}), "zero metrics")


# -----------------------------------------------------------------------------
# 6. Bundle audit fixtures
# -----------------------------------------------------------------------------

def make_bundle(tmp):
    for name in V.BUNDLE_FILES:
        shutil.copyfile(os.path.join(HERE, name), os.path.join(tmp, name))


def edit(tmp, name, old, new):
    path = os.path.join(tmp, name)
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    expect(old in text, f"fixture anchor missing in {name}: {old!r}")
    with open(path, "w", encoding="utf-8", newline="") as fh:
        fh.write(text.replace(old, new, 1))


def append(tmp, name, extra):
    with open(os.path.join(tmp, name), "a", encoding="utf-8", newline="") as fh:
        fh.write(extra)


def write(tmp, name, text):
    with open(os.path.join(tmp, name), "w", encoding="utf-8", newline="") as fh:
        fh.write(text)


def bundle_case(mutate, code):
    with tempfile.TemporaryDirectory() as tmp:
        make_bundle(tmp)
        mutate(tmp)
        expect_refusal(code, V.run_bundle_audit, tmp)


def _strip_theorems(tmp):
    for name in V.LEAN_MODULES:
        write(tmp, name, "-- " + V.SPDX_TAG + "\nnamespace M\nend M\n")
    write(tmp, V.VERIFY_AXIOMS_FILE, "-- " + V.SPDX_TAG + "\n")


def test_bundle_audit():
    with tempfile.TemporaryDirectory() as tmp:
        make_bundle(tmp)
        res = V.run_bundle_audit(tmp)
        expect(res["bundle_files"] == len(V.BUNDLE_FILES), "bundle file count")
        expect(res["public_theorems"] == res["axiom_targets"] and res["axiom_targets"] >= 200, "theorem coverage")
        os.mkdir(os.path.join(tmp, ".lake"))
        write(tmp, os.path.join(".lake", "ignored.txt"), "x")
        V.run_bundle_audit(tmp)
        append(tmp, "RatQ.lean", "\n-- a comment mentioning sor" + "ry is allowed\n")
        V.run_bundle_audit(tmp)
    expect(V.bundle_file_list(HERE) == sorted(V.BUNDLE_FILES), "live bundle file list")
    lean = "HarderNarasimhanPolygon.lean"
    bundle_case(lambda t: write(t, "notes.txt", "x"), "ERR_BUNDLE_FILES")
    bundle_case(lambda t: os.remove(os.path.join(t, "LICENSE")), "ERR_BUNDLE_FILES")
    bundle_case(lambda t: edit(t, "lean-toolchain", "v4.36.0", "v4.35.0"), "ERR_TOOLCHAIN")
    bundle_case(lambda t: edit(t, "lake-manifest.json", '"packages": []', '"packages": [{"name": "x"}]'),
                "ERR_NONEMPTY_PACKAGES")
    bundle_case(lambda t: append(t, lean, "\r\n"), "ERR_CRLF")
    bundle_case(lambda t: edit(t, "RatQ.lean", V.SPDX_TAG, "license"), "ERR_SPDX_HEADER")
    bundle_case(lambda t: append(t, "ATTRIBUTION.md", V.LEAK_NEEDLES[0] + "user\n"), "ERR_LEAK")
    bundle_case(lambda t: append(t, "ATTRIBUTION.md", V.LEAK_NEEDLES[1] + "user\n"), "ERR_LEAK")
    bundle_case(lambda t: append(t, "ATTRIBUTION.md", V.LEAK_NEEDLES[3] + "\n"), "ERR_LEAK")
    bundle_case(lambda t: append(t, lean, "\n" + LEAN_TRIGGERS["LEAN_SORRY"] + "\n"), "ERR_LEAN_FORBIDDEN")
    bundle_case(lambda t: append(t, V.VERIFY_AXIOMS_FILE, LEAN_TRIGGERS["LEAN_IMPORT_MATHLIB"] + "\n"),
                "ERR_LEAN_FORBIDDEN")
    bundle_case(lambda t: append(t, "RatQ.lean", "\nnamespace RatQ\ntheorem add_comm : True := trivial\nend RatQ\n"),
                "ERR_DUP_THEOREM_NAME")
    bundle_case(lambda t: append(t, V.VERIFY_AXIOMS_FILE, "#print axioms RatQ.add_comm\n"), "ERR_DUP_AXIOM_TARGET")
    bundle_case(lambda t: edit(t, V.VERIFY_AXIOMS_FILE, "#print axioms RatQ.add_comm\n", ""), "ERR_AXIOM_COVERAGE")
    bundle_case(lambda t: append(t, lean, "\ntheorem extra_unaudited : True := trivial\n"), "ERR_AXIOM_COVERAGE")
    bundle_case(_strip_theorems, "ERR_NO_AXIOM_TARGETS")
    bundle_case(lambda t: append(t, V.PY_FILES[1], "\nX_CONST = 1" + ".5\n"), "ERR_AST_HYGIENE")
    with tempfile.TemporaryDirectory() as tmp:
        write(tmp, "a.txt", "x\r\ny")
        expect_refusal("ERR_CRLF", V.read_text, tmp, "a.txt")
        write(tmp, "b.txt", "x\ny")
        expect(V.read_text(tmp, "b.txt") == "x\ny", "read_text")


# -----------------------------------------------------------------------------
# 7. Live-Lean result checkers and receipt manifest
# -----------------------------------------------------------------------------

def test_live_checkers():
    expect(V.check_lake_build(0, "Build completed successfully (16 jobs)."), "clean build")
    expect_refusal("ERR_LAKE_BUILD_RC", V.check_lake_build, 1, "error: x")
    expect_refusal("ERR_LAKE_BUILD_WARNING", V.check_lake_build, 0, "warning: A.lean:3:0: unused variable")
    expect_refusal("ERR_LAKE_BUILD_WARNING", V.check_lake_build, 0, "x\nA.lean:1:0: warning: y")
    expect(V.ok_no_warnings("info: theorem warning_free") and not V.ok_no_warnings("warning: z"), "warning regex")
    good = ("info: V.lean:1:0: 'A.a' depends on axioms: [propext, Quot.sound]\n"
            "'A.b' depends on axioms: [propext]\n"
            "'A.c' does not depend on any axioms\n")
    expect(V.parse_axiom_output(good) == {"A.a": ["propext", "Quot.sound"], "A.b": ["propext"], "A.c": []}, "parse")
    names = ["A.a", "A.b", "A.c"]
    expect(V.check_axiom_audit(0, good, names) == 3, "good audit")
    expect_refusal("ERR_LIVE_LEAN_RC", V.check_axiom_audit, 1, good, names)
    expect_refusal("ERR_AXIOM_SET_MISMATCH", V.check_axiom_audit, 0, good, names + ["A.d"])
    expect_refusal("ERR_AXIOM_SET_MISMATCH", V.check_axiom_audit, 0, good, names[:2])
    primed = "'A.e'' depends on axioms: [propext]\n'A.f'' does not depend on any axioms\n"
    expect(V.parse_axiom_output(primed) == {"A.e'": ["propext"], "A.f'": []}, "primed theorem names")
    bad = good + "'A.d' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    expect_refusal("ERR_FORBIDDEN_AXIOM_LIVE", V.check_axiom_audit, 0, bad, names + ["A.d"])
    bad2 = good + "'A.d' depends on axioms: [sorryAx]\n"
    expect_refusal("ERR_FORBIDDEN_AXIOM_LIVE", V.check_axiom_audit, 0, bad2, names + ["A.d"])


def _write_receipt(tmp, rows):
    lines = ["# receipt", "", "| File | SHA-256 |", "| :--- | :--- |"]
    lines += [f"| `{name}` | `{digest}` |" for name, digest in rows]
    write(tmp, V.RECEIPT_FILE, "\n".join(lines) + "\n")


def test_receipt_manifest():
    with tempfile.TemporaryDirectory() as tmp:
        make_bundle(tmp)
        names = [f for f in V.BUNDLE_FILES if f != V.RECEIPT_FILE]
        rows = [(n, V.sha256_file(os.path.join(tmp, n))) for n in names]
        _write_receipt(tmp, rows)
        expect(V.check_receipt_manifest(tmp) == len(names), "receipt ok")
        _write_receipt(tmp, rows[1:])
        expect_refusal("ERR_RECEIPT_MANIFEST_FILES", V.check_receipt_manifest, tmp)
        _write_receipt(tmp, rows + [("extra.txt", "0" * 64)])
        expect_refusal("ERR_RECEIPT_MANIFEST_FILES", V.check_receipt_manifest, tmp)
        _write_receipt(tmp, [(rows[0][0], "0" * 64)] + rows[1:])
        expect_refusal("ERR_RECEIPT_SHA256", V.check_receipt_manifest, tmp)
    expect(V.sha256_file(os.path.join(HERE, "LICENSE")) == V.sha256_file(os.path.join(HERE, "LICENSE")), "sha stable")


# -----------------------------------------------------------------------------
# 8. Gate injection over every suite and exported checker
# -----------------------------------------------------------------------------

def _suite_args():
    ranks = V.coverage_ranks(V.FIB_ROWS)
    fib = (ranks, V.FIB_X, V.FIB_Y, V.FIB_Z, V.FIB_U, V.FIB_V, V.FIB_S)
    const = [[[q(1)], [q(1)]], [[q(2)], [q(2)]]]
    return {
        "run_suite_part_a": (),
        "run_suite_part_b": (),
        "run_suite_part_c": (),
        "run_r5_must_fail_suite": (),
        "run_bundle_audit": (HERE,),
        "check_intertwiner": (V.mat_id(2), [0, 0], [[q(1)]]),
        "check_boltzmann_all_beta_certificate": (const, [0, 1], 2, 0, [q(1)], [q(2)]),
        "verify_hn_filtration": ([0, 1, 2], [0, 3, 4], [0, 1, 2]),
        "check_polymatroid": (ranks,),
        "check_fibring": fib,
        "require_tier0_pure_init": (["propext"],),
        "require_decl_safe": (GOOD_DECL,),
        "check_non_vacuous_stmt": ([("atom", 0)], ("atom", 1), {0: True}),
        "validate_fca_verdict_json": (json.dumps(V.valid_verdict_packet()), "polymatroid-fibring-drop"),
        "_unique_json_pairs": ([("a", 1)],),
        "read_text": (HERE, "LICENSE"),
        "check_lake_build": (0, "Build completed successfully"),
        "check_axiom_audit": (0, "'A.a' depends on axioms: [propext]\n", ["A.a"]),
    }


# Number of distinct gated call sites per suite, by predicate (pinned against the source).
GATE_MANIFEST = {
    "run_suite_part_a": {"ok_markov_kernel": 6, "ok_detailed_balance": 5, "ok_intertwines": 3, "ok_eq": 13},
    "run_suite_part_b": {"ok_eq": 7, "ok_lt": 1, "ok_joint_fibring": 2, "ok_at_least": 1},
    "run_suite_part_c": {"ok_eq": 3, "ok_at_least": 1, "ok_decl_safe": 1, "ok_tier0": 2, "ok_accepts": 3},
    "run_r5_must_fail_suite": {"ok_refuses": 28, "ok_lumpable_at": 1, "ok_fibring_identity": 1},
    "run_bundle_audit": {"ok_set_eq": 2, "ok_eq": 2, "ok_spdx_header": 1, "ok_empty": 2, "ok_no_duplicates": 2,
                         "ok_at_least": 1, "ok_zero_metrics": 1},
    "check_intertwiner": {"ok_intertwines": 1},
    "check_boltzmann_all_beta_certificate": {"ok_poly_len_bound": 1, "ok_no_duplicates": 1, "ok_enough_samples": 1,
                                             "ok_lumpable_at": 2},
    "verify_hn_filtration": {"ok_profile_shape": 1, "ok_rank_strict": 1, "ok_hn_endpoints": 1,
                             "ok_strictly_increasing": 1, "ok_slopes_strict_dec": 1, "ok_semistable": 1,
                             "ok_global_envelope": 1, "ok_strict_outside": 1, "ok_subchain_strict_domination": 1},
    "check_polymatroid": {"ok_rank_table": 1, "ok_normalized": 1, "ok_monotone": 1, "ok_submodular": 1},
    "check_fibring": {"ok_fibring_hypotheses": 1, "ok_nonneg": 1, "ok_fibring_identity": 1, "ok_fibring_drop": 1},
    "require_tier0_pure_init": {"ok_tier0": 1},
    "require_decl_safe": {"ok_decl_safe": 1},
    "check_non_vacuous_stmt": {"ok_not_self_assuming": 1, "ok_no_false_premise": 1, "ok_no_duplicates": 1,
                               "ok_not_tt_goal": 1, "ok_hyps_satisfied": 1},
    "validate_fca_verdict_json": {"ok_is_dict": 1, "ok_has_keys": 2, "ok_only_keys": 2, "ok_expected_id": 1,
                                  "ok_commit": 1, "ok_verdict": 1, "ok_text_or_null": 2, "ok_obj_or_null": 1,
                                  "ok_axioms_field": 1, "ok_built_requirement": 5, "ok_nonempty_text": 1,
                                  "ok_final_tool_version": 1},
    "_unique_json_pairs": {"ok_no_duplicates": 1},
    "read_text": {"ok_eq": 1},
    "check_lake_build": {"ok_eq": 1, "ok_no_warnings": 1},
    "check_axiom_audit": {"ok_eq": 1, "ok_set_eq": 1, "ok_tier0": 1},
}


def run_suite_with_hook(suite, args, hook):
    names = [n for n in dir(V) if n.startswith("ok_") and callable(getattr(V, n))]
    originals = {n: getattr(V, n) for n in names}

    def wrap(name, orig):
        def wrapper(*a, **kw):
            frame = sys._getframe(1)
            res = orig(*a, **kw)
            if frame.f_code.co_name == suite:
                return hook(name, frame.f_lineno, res)
            return res
        return wrapper

    for n in names:
        setattr(V, n, wrap(n, originals[n]))
    try:
        return getattr(V, suite)(*args)
    finally:
        for n in names:
            setattr(V, n, originals[n])


def discover_sites(suite, args):
    sites = []

    def record(name, line, res):
        if (name, line) not in sites:
            sites.append((name, line))
        return res

    run_suite_with_hook(suite, args, record)
    return sites


def test_gate_injection():
    suites = _suite_args()
    expect(set(suites) == set(GATE_MANIFEST), f"manifest suites {sorted(set(suites) ^ set(GATE_MANIFEST))}")
    for suite, args in suites.items():
        sites = discover_sites(suite, args)
        counts = dict(Counter(name for name, _ in sites))
        expect(counts == GATE_MANIFEST[suite], f"{suite}: gate manifest mismatch {counts}")
        for site in sites:
            def invert(name, line, res, site=site):
                return (not res) if (name, line) == site else res
            try:
                run_suite_with_hook(suite, args, invert)
            except V.VerificationFailure:
                continue
            raise TestFailure(f"{suite}: inverted gate {site} did not refuse")


def main():
    tests = [test_primitives, test_part_a_guards, test_part_b_hn_guards, test_part_b_polymatroid_guards,
             test_part_c_classifier, test_part_c_non_vacuity, test_part_c_schema, test_lean_text_processing,
             test_bundle_audit, test_live_checkers, test_receipt_manifest, test_gate_injection]
    for t in tests:
        t()
    print(f"OK: {len(tests)} test groups passed")


if __name__ == "__main__":
    main()
