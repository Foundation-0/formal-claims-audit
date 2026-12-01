<!-- SPDX-License-Identifier: MIT -->
# Attribution

Copyright (c) 2026 The BoltzmannLumpabilityMetaShield authors. Released under the MIT License (see `LICENSE`).

## Licensing coverage

- `.lean`, `.py`, `.toml` and `.md` files carry an `SPDX-License-Identifier: MIT` header. In the
  Python files it appears both as a comment and in the module docstring.
- `lean-toolchain` and `lake-manifest.json` cannot carry comments. They are covered by `LICENSE`.
- No third-party code is included. The bundle depends only on the Lean 4 core library (`Init`);
  `lake-manifest.json` lists no packages.

## Prior art (mathematics, not code)

The formalized results restate or specialize classical work. None of them is claimed as new
mathematics; what this bundle adds is a pure-`Init`, exact-rational mechanization.

- J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960. Lumpability of finite
  Markov chains (`BoltzmannLumpability`).
- G. Harder and M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. 212 (1975). The Harder-Narasimhan filtration. `HarderNarasimhanPolygon`
  formalizes only the combinatorial concave polygon (upper hull) of one rank/degree profile.
- Work of J.-B. Bost on slopes and Harder-Narasimhan polygons of Hermitian vector bundles in
  Arakelov geometry, and D. R. Grayson, *Reduction theory using semistability*, Comment. Math. Helv.
  59 (1984). Concave polygons and canonical filtrations.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58,
  Elsevier, 2005. Polymatroids, submodularity, coverage functions.
- W. T. Gowers, B. Green, F. Manners and T. Tao, *On a conjecture of Marton*, 2023 (arXiv:2311.05762).
  Entropic Ruzsa distance and the fibring identity. `HarderNarasimhanPolygon.RatPolymatroid`
  proves a polymatroid analogue in which entropy is replaced by an integer polymatroid rank.
- Univariate polynomial root counting (factor theorem) over a field: standard algebra.
