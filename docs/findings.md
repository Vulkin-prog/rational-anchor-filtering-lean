# Findings from the formalization

The locations refer to the unmodified [source edition](https://doi.org/10.5281/zenodo.23338707). The formalization, including the new arguments below, was developed with OpenAI Codex (GPT-6). These notes distinguish a change to the proof, a discrepancy in the software description and a clarification of the contract.

## An integer certificate with a sharp example

**§3, Theorem 3.1.** The original proof uses a symmetric body and a strict area inequality. It is valid. Rounding in the parameter search and half-integral shears led us to look for an entirely discrete argument.

Take R rows, let m = ⌊R/2⌋ and use points (u,j) with 0 ≤ j < R, 0 ≤ u ≤ B and Hm ≤ u+Hj ≤ Hm+B. The jth row has max(0,B+1−H|j−m|) points. Summation gives a sufficient condition

$$p+H m(R-m)<R(B+1).$$

Map a point to u−jx modulo p. Two different points with the same residue must lie in different rows because B < p. Order by row number. Their difference (a,d) has 1 ≤ d < R. The two strips bound a and a+Hd. All intermediate terms lie between the endpoints. As d < p, removing the gcd preserves the congruence, and primeness excludes zero in each ordinary window.

* R = D recovers the published strict area test, with d < D even without the shape hypothesis HD ≤ 2B.
* R = D+1 uses the allowed endpoint d = D. For fixed R the least B certified by the displayed inequality is ⌊(p+H m(R−m))/R⌋. This is a sufficient radius, with no universal optimality claim.
* At p = 101, H = 4 and D = 4, the published area test gives 30. The integer test with R = 5 gives 25. For the start 38 the residues of 38d are 38, 76, 13 and 51. Under |a| ≤ 24, only d = 3 is possible and a = 13 gives a+4d = 25. This rules out every smaller radius. The old row at start 19 still works with radius 25.

[Cover](../RationalAnchors/Cover.lean) and [Parameters](../RationalAnchors/Parameters.lean) check the argument, including degenerate rows, the strict inequality and sharpness. The measured workers still use the published area and capacity checks. Changing their parameters would require separate checks and new measurements.

## Which screen ran

**§4.2, paragraph after Lemma 4.2.** The article describes the retained screen as testing every placement. That description can change which candidates a reader expects to survive. It does not change the proof of the bilateral bound.

The public [source snapshot](https://github.com/Vulkin-prog/rabung-atlas32/tree/2a11161d32efa50649173d3e77063a2fd763fd21/reproducibility/gpu_method/source) gives direct evidence. Paths below start inside that directory.

| Location | Observation |
|---|---|
| [engine32/src/gpu_pipeline.cuh, lines 323–329](https://github.com/Vulkin-prog/rabung-atlas32/blob/2a11161d32efa50649173d3e77063a2fd763fd21/reproducibility/gpu_method/source/engine32/src/gpu_pipeline.cuh#L323-L329) | Both direct `screen` calls pass mode 1. One can use the current profile bound capped at 256. |
| [engine33/src/gpu_pipeline.cuh, lines 322–328](https://github.com/Vulkin-prog/rabung-atlas32/blob/2a11161d32efa50649173d3e77063a2fd763fd21/reproducibility/gpu_method/source/engine33/src/gpu_pipeline.cuh#L322-L328) | Same choice in the wider path. |
| [engine32/vendor/research/src/profile_masks.hpp, lines 42–83](https://github.com/Vulkin-prog/rabung-atlas32/blob/2a11161d32efa50649173d3e77063a2fd763fd21/reproducibility/gpu_method/source/engine32/vendor/research/src/profile_masks.hpp#L42-L83) | Nested balanced budgets on coarse bits. The residual fine test passes mode 1. |

We also compared the upstream include chain at the packet identity `f2d515c383776d3f915b87423ea101029d041bc5` cited in §9. The file `two_cuts.hpp`, SHA-256 `9be917bf8ce44fa346f66523e044815d2b3ed3bb35a9ca38c6e2c4c4f373cd5c`, distinguishes the balanced test from mode 4. The build define `KIT_FILTER_MODE=4` affects a separate wheel filter. This upstream comparison supplements the publicly linked call sites. Access to the full packet is restricted. No upstream source is redistributed here.

For a three-position anchor [0,2] and screening length 7, take the only known mismatches at −3 and 3. Each possible window contains a mismatch. The balanced test has left budget 2 and right budget 3, so it misses the left one and keeps the anchor. `filters_differ` proves the separation. `balanced_safe` and `placement_survives` show that both rules are safe. Mode 4 keeps the candidate when the excess exceeds 32. The correction concerns the description of the measured method and assigns no timing to mode 4.

## Two thresholds and the last tie

**§§4.3–4.4, Theorem 4.3.** A geometric q-window supplies the anchor. A filter may test a longer length h bounded by the current verified run. A proof using only the q-window could leave this test unjustified. Choose a length-h placement inside the maximum containing the anchor by starting at min(x,l+M−h), with [l,l+M) the maximum. This uses t ≤ q ≤ h ≤ M. A test may see unknown colours beyond the table, but it cannot see a true contradiction inside this placement.

`placement`, `scheduled_anchor`, `every_maximum` and `exact_profile` prove the steps in that order. The latter constructs an actual reduction before proving uniqueness. Comparison with every maximum handles ties, including the right-end interval whose cover may start earlier. `example_execution` checks the case q = 5, h = 7. The code variable for h is `s`, distinct from the period q−t+1.

## The reciprocal oracle

**§8.1.** The proof makes the ordered multiplications, the reciprocal, the floor cast and the interpretation of a wrapped unsigned difference explicit. `Nearest64.error` derives the local unit-roundoff bound by comparison with a representable grid point. `rounding_exists` supplies a grid-valued example so the specification is consistent. The proof does not assume the quotient error as an input. An implementation must still respect the rounding contract and the stated cast interpretation. Compiler flags or hardware changing these semantics require a new argument.
