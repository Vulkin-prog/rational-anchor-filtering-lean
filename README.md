# Rational anchors for exact power-residue scans

[Lean 4.37.0](lean-toolchain) · [Mathlib `b19a33db3379`](lake-manifest.json) · [Local comparison](docs/comparator-report.json) · [Statement rendering](docs/rendering.json)

This project formalizes the mathematical guarantees in Brice Pouly’s [article on rational-anchor filtering](https://doi.org/10.5281/zenodo.23338707). It targets one Palomar record. The eleven statements in [Challenge.lean](Challenge.lean) include all five numbered results in the cited edition. [Solution.lean](Solution.lean) connects them to the proof library.

For each ordinary interval in the nonzero part of a prime field, a finite collision argument constructs a short row of signed numerators. Periodic sampling still hits every relevant run, even when the geometric length and the screening length differ. If generation, filtering and completion meet their local contracts, the reported maximum, smallest witness, neutral prefix and boundary threshold are forced. A separate proof treats the dense oracle’s low-word arithmetic and nearest rounding. The result concerns the stated operations and execution hypotheses. Device code, compiler transformations, scheduling and timings remain outside the Lean claim.

Two consequences of the formalization are useful for reading the article.

* At prime 101 and denominator cap four, the uniform radius for five terms can be reduced from 30 to 25. An interval beginning at 38 rules out 24. This gain concerns a mathematical certificate. No speed measurement uses the new criterion.
* A balanced two-cut test and a screen over all window placements can return different masks. Both preserve real placements. The recorded workers call the balanced test.

## Reading and replay

1. Read the [statement map](docs/coverage.md) alongside [Challenge.lean](Challenge.lean), especially `Snapshots`, `Successful` and `Nearest64`. The latter is a local accuracy hypothesis with a proved witness.
2. Start the proof in [Cover](RationalAnchors/Cover.lean), [Geometry](RationalAnchors/Geometry.lean), [Success](RationalAnchors/Success.lean) and [Profile](RationalAnchors/Profile.lean). [Example](RationalAnchors/Example.lean) checks the worked example by kernel reduction.
3. See [the findings](docs/findings.md), [source identifiers](docs/source.json), [original TeX and PDF concordance](docs/concordance.md), [axiom inventory](docs/axioms.json), [checksums and local checks](docs/validation.json), [comparison report](docs/comparator-report.json) and [local Verso rendering check](docs/rendering.json).

From a new checkout with Elan, Python 3.11 or later and Bubblewrap on Linux, run

```sh
lean --version
lake exe cache get
lake build
python3 scripts/axioms.py --check
lake comparator --paranoid --json
```

Lean and Mathlib are pinned to `v4.37.0`. Only the eleven advertised placeholders in Challenge use `sorry`. The proved library and Solution have none. The comparison checks the statements and their definition closures, and replays the selected solution with all six bundled verifiers. The separate inventory audits all 140 explicitly named public definitions and theorems, including the eleven exported theorems. Names outside the selection are supporting material. A local pass leaves the registry’s own preflight, rendering and review to Palomar.

The code was produced using OpenAI Codex (GPT-6) at the author’s request. Brice Pouly is the author of the mathematical source and the project owner. The review here is AI-assisted. The code is [Apache-2.0](LICENSE). The text of the article and revisions to it retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External projects and archives retain their own licences.

## Revised article

[PDF](paper/GPU_METHOD_EN.pdf) · [LaTeX with inline references](paper/GPU_METHOD_EN.tex) · [Bibliography review](docs/bibliography.md) · [Critical review and replay instructions](docs/counter-review.md)

The revised text cites proof commit `5724ff96a805e42b047efc98a82de13de63eb10c`. That revision used a release candidate. The current project keeps the same Lean files and reruns the checks on the stable release. A prospective Palomar submission can point at the repository root with the article included. Neither publication nor registry acceptance is asserted.
