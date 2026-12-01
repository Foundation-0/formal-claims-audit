<!-- SPDX-License-Identifier: MIT -->
# Verification receipt

Bundle: `BoltzmannLumpabilityMetaShield` (Lean 4 `leanprover/lean4:v4.36.0`, pure `Init`, no
Mathlib, `lake-manifest.json` lists no packages). Everything below can be reproduced from the
files in this bundle alone. No external repository, commit or file outside the bundle is
cited as verified.

## 1. Gates

| Gate | Command | Result |
| :--- | :--- | :--- |
| Lean build | `lake build` (clean `.lake/build`) | RC 0, **0 warnings, 0 errors**, 16 jobs |
| Axiom audit | `lake env lean VerifyAxioms.lean` | RC 0; **212/212** public theorems printed; 158 `[propext, Quot.sound]`, 28 `[propext]`, 26 no axioms; **0** outside `[propext, Quot.sound]` |
| Axiom coverage | exact set equality, public theorems of the 4 modules vs `#print axioms` targets | 212 = 212 (RatQ 73, BoltzmannLumpability 30, HarderNarasimhanPolygon 62, MetaObserverShield 47); 0 duplicates |
| Python parity, verifier | `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_boltzmann_hn_shield.py` | RC 0 under all three modes, identical output |
| Python parity, tests | same three modes on `test_boltzmann_hn_shield_r5.py` | RC 0 under all three modes, identical output (`OK: 12 test groups passed`) |
| Bytecode hygiene | `find . -name __pycache__` (excluding `.lake`) after all runs | 0 directories |
| Mutation testing | AST mutation of `verify_boltzmann_hn_shield.py`, test command `python3 -I -B test_boltzmann_hn_shield_r5.py`, no mutant cap, 4 workers | null mutant passes; **151/151 mutants killed (100%)**, 0 survivors |
| Static audit | safety scan, host-hygiene scan and Lean audit of a clean copy of the bundle (project imports `RatQ`, `BoltzmannLumpability`, `HarderNarasimhanPolygon`, `MetaObserverShield` allowed) | PASS, **0 findings** |
| AST hygiene (computed, both `.py` files) | `ast_hygiene_metrics` in the verifier | `ast.Assert` = 0, `ast.Div`/`ast.FloorDiv` = 0, `float_consts` = 0, `complex_consts` = 0, disallowed imports = 0 |
| Lean static scan | comment- and string-stripped word-boundary scan of all 5 `.lean` files | 0 hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `set_option`, `csimp`, `Classical`, `ofReduceBool`, `trustCompiler`, `import Mathlib`, `import Lean` |
| Bundle hygiene | verifier `run_bundle_audit` | exact shipped-file set, SPDX header on every `.lean`/`.py`/`.toml`/`.md`, no CR bytes, no host paths, internal identifiers or vendor names |
| Receipt manifest | verifier `check_receipt_manifest` | SHA-256 of every shipped file other than this receipt matches section 5 |

The verifier's `main()` runs the Lean build and axiom audit itself and fails closed: any
warning, a non-zero return code, a missing or extra theorem name, or an axiom outside Tier 0
raises a named `VerificationFailure`.

Note on this round: the live axiom-output parser previously matched theorem names with
`'([^']+)'`, which truncated names ending in a prime (`RatQ.finSum_ite_eq'`) and made the live
gate fail with `ERR_AXIOM_SET_MISMATCH`. It now matches `'(\S+)'`, and the test suite has a
regression case for primed names. All gates above were re-run after that edit.

## 2. Verdict-schema validator (`validate_fca_verdict_json`)

A clean-room implementation of a 13-key formal-claim verdict record. Rules, all enforced with
named error codes:

- Strict JSON parsing: duplicate keys are rejected (`ERR_JSON_DUP_KEY`), and so are `NaN`,
  `Infinity` and `-Infinity` (`ERR_JSON_NONSTD_CONST`). The top level must be an object.
- Exactly the 13 keys `id`, `source_commit`, `verdict`, `axioms`, `source_repo`, `claim`,
  `claim_link`, `command`, `output_summary`, `reviewer`, `lab_statement`,
  `independent_statement`, `tool`. Missing keys are rejected (`ERR_SCHEMA_MISSING_FIELD`), and so
  are unknown keys (`ERR_SCHEMA_UNKNOWN_KEY`).
- `id` must equal the expected id. `source_commit` must be exactly 40 hex digits.
- `verdict` must be one of `faithful`, `weaker`, `stronger`, `different`, `does not build`.
- Text fields are strings or `null`. `lab_statement` is `{file, name, lean}`,
  `independent_statement` is `{lean, source, author}` and `tool` is
  `{name, version, lean_version}`. Each is an object with exactly those sub-keys or `null`.
  Unknown sub-keys are rejected (`ERR_SCHEMA_SUB_UNKNOWN_KEY`). `axioms` is `null` or a list of
  strings.
- Build consistency: any verdict other than `does not build` claims a completed build. It
  therefore requires all of the following:
  - non-null `axioms`;
  - a non-empty `reviewer`;
  - non-null `lab_statement` and `independent_statement`;
  - a final `tool.version`, which may not contain `pending` or `not-run`.

  The schema thus rejects a `faithful` verdict with missing build evidence.

## 3. Formalized content and honest scope

All theorems below are printed by `VerifyAxioms.lean` and depend on at most
`[propext, Quot.sound]`.

- **`RatQ`**: a constructive rational field `Q` built as a quotient of normalized fractions.
  - Field laws: `mul_inv_cancel` and `div_mul_cancel` carry a `≠ 0` guard, and `inv 0 = 0` by
    definition.
  - Finite sums over `Fin n`: Fubini (`finSum_comm`), fibre decomposition (`finSum_fiber`) and
    indicator sums (`finSum_ite_eq`, `finSum_ite_eq'`).
  - The ordered additive embedding `ofInt`.
  - Exact univariate polynomials with the factor theorem (`eval_sub_eq_mul_quotLinear`) and
    root-count rigidity (`poly_eval_zero_of_roots`).
- **`BoltzmannLumpability`**:
  - Kemeny-Snell lumpability as an intertwining equivalence (`intertwiner_iff_kemeny_snell`).
  - The lumped kernel is Markov for a surjective partition map.
  - Semigroup and shadow evolution (`lumpability_semigroup`, `lumpability_shadow_evolution`).
  - Detailed balance and Boltzmann equilibrium are preserved under lumping.
  - All-temperature rigidity (`boltzmann_lumpability_all_beta`): lumpability at `2·maxCost+1`
    distinct parameters `q` implies lumpability at every `q`.
  - A sharp 3-state reversible witness that agrees at step 1 and leaks at step 2, with a defect of
    `1/36` (`witness3_*`).
  - **Scope:** `BoltzmannGraph` edge weights are arbitrary rational polynomials in `Q[q]` of
    length at most `maxCost+1`, and negative coefficients are allowed. The rigidity theorem holds
    in that generality. The physical integer-cost case is a special case.
    `boltzmannKernel G q` is a Markov kernel only under nonnegative weights at `q` and nonzero
    partition functions (`boltzmannKernel_isMarkov`). Real exponentials `e^{-β}` are not
    formalized; `q` is an exact rational parameter.
- **`HarderNarasimhanPolygon`**:
  - Slopes are compared through cleared-denominator integer cross-products, so no division
    occurs.
  - Main results: global upper-envelope domination (`hn_global_upper_envelope`), uniqueness
    (`hn_filtration_unique`), constructive existence (`hnFiltration_isHN`, `hn_exists_unique`),
    sub-chain strict domination, and the strictly concave full-chain case.
  - **Scope:** this is the combinatorial concave polygon (upper hull) of one finite rank/degree
    profile. It does not formalize HN filtrations of vector bundles, lattices or Hermitian
    bundles.
  - **`RatPolymatroid`**: an integer polymatroid on `Fin m` with three axiom fields: normalized,
    monotone, and submodular, where submodularity is the field `rank_submod : IsSubmodular rank`.
    - `condMutualInfo_nonneg` is derived from `IsSubmodular` and monotonicity.
    - `rank_absorb` uses submodularity.
    - `polymatroid_fibring_identity` is the identity d(X,Y;Z) = d(U,V;S) + d(X|U;Y|V;Z) + I(Z : U∪V | S), under four determinacy hypotheses. It is proved through `rank_absorb`, so it is not a definitional telescoping.
    - `polymatroid_fibring_drop_le` follows from the nonnegativity of conditional mutual
      information.
    - Non-vacuity: `coveragePolymatroid` is proved submodular (`coverRank_submod`). On the
      concrete `Fin 6` witness `fibWitness`, all four hypotheses hold, the defect is exactly `1`,
      and the drop is strict.
    - This is a polymatroid analogue of the entropic fibring identity, not a statement about
      Shannon entropy.
- **`MetaObserverShield`**:
  - A 3-tier axiom lattice (`Tier0_PureInit`, `Tier1_Classical`, `Rejected_Unsound`) with join
    laws.
  - An axiom-profile classifier with soundness, monotonicity and append results
    (`classifyProfile_*`, `classifyAudit_*`).
  - A fail-closed declaration filter (`isDeclSafe`).
  - A decidable non-vacuity guard (`checkNonVacuousStmt`, sound by `nonVacuousStmt_sound`).
  - **Scope:** this is an abstract algebraic model. Every guarantee holds relative to
    caller-supplied data: axiom names, `DeclMeta` records and `PropExpr`/`FormalStmt`
    skeletons. The module does not read a Lean environment and does not inspect `.olean`
    binaries.
    - `AxiomId` constructors (`axPropext`, `axQuotSound`, `axClassicalChoice`,
      `axSorrySentinel`, `axReduceBool`, `axTrustCompiler`, `custom`) are data, not Lean
      axioms.
  - **`ctorIdx` scope:** `isAllowedCtorIdxImpl` accepts only a record that is all of the
    following:
    - flagged compiler-generated;
    - not unsafe;
    - `implKind = .compilerCtorIdx ind` with `ind` non-empty;
    - named exactly `ind ++ ".ctorIdx._impl"`.

    `implemented_by`-style, `extern`-style, unsafe and forged records are rejected. Whether Lean
    4.36.0 emits `<Ind>.ctorIdx._impl` was observed with a separate meta-program, which is not
    shipped, so the bundle does not prove it. The flags are trusted inputs.
  - **R7 scope:** R7 is syntactic. It rejects only the literal goal `.tt`.
    `r7_syntactic_scope` proves that the semantic tautology `atom 0 ∨ ¬ atom 0` is accepted.
    R4 (self-assumption), R5 (explicit `False` premise), R6 (duplicate premises, at any
    position) and the satisfiability witness are checked as stated in `checkNonVacuousStmt`.

## 4. Self-contained R5 must-fail controls and prior art

`run_r5_must_fail_suite` feeds domain-valid failing inputs to the real exported checkers and
requires the exact refusal code. There are 30 refusals in total:

- a non-lumpable 3-state chain;
- an all-temperature certificate that is too short (`2 = 2·maxCost` parameters);
- non-lumpability exposed at `q = 2/3`;
- an HN chain with increasing slopes;
- an HN chain that omits an extreme vertex;
- `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` and `Classical.choice` axiom profiles;
- four forged or unsafe `ctorIdx._impl`/`extern` records;
- the five non-vacuity rules;
- eight otherwise-valid verdict packets, one per schema violation: a duplicate key, `NaN`, a
  short commit, an unknown key, an unknown sub-key, `faithful` with null axioms, a pending tool
  version, and a null reviewer;
- a non-submodular rank function;
- a fibring-hypothesis violation and the identity failing off-hypothesis.

`test_boltzmann_hn_shield_r5.py` covers further cases (12 groups). It inverts every gated
`require(ok_*)` call site in turn and checks that the enclosing suite refuses.

Law-4 prior art (no new mathematics is claimed):

| Source | Formalized here | Tag |
| :--- | :--- | :--- |
| Kemeny & Snell, *Finite Markov Chains*, 1960 | lumpability, intertwining, lumped kernel | N0 (restatement) |
| Harder & Narasimhan, Math. Ann. 212, 1975 | combinatorial concave HN polygon of one rank/degree profile | N1 (combinatorial specialization) |
| Bost (slopes / HN polygons in Arakelov geometry) | concave polygon, canonical filtration | N1 (combinatorial specialization) |
| Grayson, Comment. Math. Helv. 59, 1984 | concave polygon, canonical filtration | N1 (combinatorial specialization) |
| Fujishige, *Submodular Functions and Optimization*, 2nd ed., 2005 | polymatroid axioms, submodularity, coverage functions, CMI nonnegativity | N0 (restatement) |
| Gowers, Green, Manners & Tao, arXiv:2311.05762, 2023 | fibring identity, polymatroid analogue | N1 (integer-polymatroid analogue) |
| Factor theorem / root counting over a field | `RatQ.Poly` rigidity | N0 (restatement) |

N2 (new-result) claims: **none**.

## 5. Manifest (every shipped file except this receipt)

| File | SHA-256 | Lines |
| :--- | :--- | ---: |
| `ATTRIBUTION.md` | `b8d1e8650ac725d24c4625c97f0378e5c5358dd4ee2eb2744bd5f635499b6ebd` | 32 |
| `BoltzmannLumpability.lean` | `8aa279f386cf1b2a0fc3224cae830ea59e419337f484b7f91151975f3bcfd17f` | 698 |
| `HarderNarasimhanPolygon.lean` | `7d3decc36500e97425cd2de78be7334c810b96e3189b39c2e75ff3110341210a` | 1473 |
| `LICENSE` | `5fa17ae84e2f78176b3a9d87e9fefc43f5b138570d2118f78246e84b69eae6ff` | 21 |
| `MetaObserverShield.lean` | `da6badd35f11d4c27ac87064f47c1d69eeb7aecd3121a86c425c1d29e6753ea0` | 673 |
| `RatQ.lean` | `623a2c355f37b56212fc1738e33d1a0c2dce4cbb32149a372883163e7a58f2c4` | 983 |
| `VerifyAxioms.lean` | `6479e81321f6525c55af3064d84a9fc1e0b525fc077fdb472b3cf5ad24d36a87` | 233 |
| `lake-manifest.json` | `8663e350e4353d3f6257019145b7736e094c65dcf0f1d84cac90301656bf57b1` | 6 |
| `lakefile.toml` | `4e6f4a56db4857afe8a4a2809be3c74ef20f5a7f8f00a280cee4b38276b5e65c` | 19 |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 1 |
| `test_boltzmann_hn_shield_r5.py` | `915ac4e8df146f38e9b174b87c99e7d85ed335d7aaf82360e32fb2b24ebd7d29` | 679 |
| `verify_boltzmann_hn_shield.py` | `f344b7e8b4ff35041e63c96f5b9e685b16090d3ba5929a6b1136f21fc16919b1` | 1237 |
