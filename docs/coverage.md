# From the article to Lean

The reference is the [Zenodo publication of 13 October 2026](https://doi.org/10.5281/zenodo.23338707). Its TeX and PDF are identified in [source.json](source.json). The TeX entry point has SHA-256 `12bfb6655308edba26726f4e8114b0f2fef66ba59635abc79da93876331a4733`. The namespace for the proofs is `RationalAnchors`. The directly compared declarations have the additional prefix `Results.`. Every auxiliary definition used by a compared type is written out in the independent Challenge. The comparator has no unspecified definitions.

## The eleven compared statements

| Published location or extension | Lean theorem | Claim and change of representation |
|---|---|---|
| Theorem 3.1 | `integer_coverage` | All starts x and all integer offsets 0 through H, with H = Q−1. Primitive, nonzero signed representatives. The discrete proof drops the shape condition and gives d < D. |
| §3, inclusive extension | `inclusive_cover` | Use D+1 rows to admit d = D. Only the finite count and the two size limits are required. |
| §3, sharp example | `radius_101` | A representation exists for each start. The lower bound at 38 concerns every denominator from one to four, even without primitivity. |
| Lemma 4.1 | `symmetric_schedule` | Reflection invariance, a hit in each q-window and a primitive folded orientation. b denotes the first possible endpoint. All phases work. For d = 1 or 2 every position is eligible for the phase test. |
| Lemma 4.2 | `bilateral_rejection` | If a run contains the anchor, two mismatches bound its length by t+i+j−2. The budget implication uses a weak upper bound on the sum and gives strict rejection. |
| §4.2, measured selection | `balanced_safe` | A real placement cannot be rejected by the balanced cuts. Unknown entries have no force. |
| §4.2, separation | `filters_differ` | For t = 3 and screening length 7 the two masks can differ. The all-placements implementation’s fallback is included. |
| Theorem 4.3 | `exact_success` | For any reflecting colour partition, the reported length N, witness W, prefix P and threshold K equal the mathematical values. Two cover criteria and per-denominator snapshots are allowed. |
| Theorem 4.3, existence | `exact_profile` | On the field-valued power partition, the mathematical answers and a correct reduction exist. Every reduction and every checked prefix give those same answers. No reference answer is supplied to this theorem. |
| Lemma 8.1 | `corrected_reciprocal` | Every pair of reduced nonnegative operands, including zero, and every positive modulus below 2³³. The quotient fits, the signed difference lies in [−p,2p) and correction returns the least nonnegative remainder. |
| §3, worked example | `literal_profile` | The maximum has length 7 at least start 19, the prefix has length 1 and the threshold is 8. The aligned anchor at 21 completes to [19,25] and its reflected partner starts at 76. |

## Assumptions of the success theorem

In [Runs](../RationalAnchors/Runs.lean) the inclusive interval [l,h] becomes [l,l+n) with n = h−l+1. The ambient interval is [1,p). `Run` requires a nonempty interval, `Complete` checks both boundaries and `Best` compares with every run. `Mirror` preserves equality, allowing reflection to change the value of the colour. `PrefixCheck` includes the first mismatch or the right edge. `threshold` uses both branches of equation (2).

The epoch partition assigns each d exactly one tuple (q,t,s,φ). Constant values on common epochs specialize these functions. The proof allows finer dependence on d. Here s is the per-profile **screening length**. The paper’s phase spacing is written out as q−t+1 in Lean. `Snapshots` asks for a real run at least as long as s, with 3 ≤ t ≤ q ≤ Q and q ≤ s. A previously verified pilot or current result supplies this run. No bound on a reference maximum is assumed.

[Geometry](../RationalAnchors/Geometry.lean) first embeds the run or a subinterval into a window of fixed length Q. The returned d determines which phase and lengths to use. `Eligible` includes the full signed table range and excludes zero. `Aligned` selects an ordinary increasing interval beginning at the residue of −b/d. The geometric window is the only one that needs the short table. A placement at length s may go outside.

[Success](../RationalAnchors/Success.lean) records a successful execution by sets. For each profile it requires

1. all eligible pairs to have been generated,
2. a generated aligned anchor with a real length-s placement to survive,
3. each retained aligned monochromatic anchor to give a reported run extending to both actual boundaries,
4. all reports, including pilot runs, to be real.

The output rule `Reduction` compares the length and then the canonical start. An output cannot be inferred merely from a failed, partial or overflowing execution. The proof establishes that **every** maximum has a reported orientation before choosing a tie. `exists_best`, `exists_prefix` and `completion_exists` prove existence. `reference_execution` constructs the sets using the balanced test and `example_execution` supplies an instance with q = 5 and s = 7.

## Supporting mathematics and boundaries

| Area | Supporting declarations or modules | Residual assumption or limit |
|---|---|---|
| §§2–3 | [Characters](../RationalAnchors/Characters.lean), `fibre_size`, `kernel_powers`, `orders_fit` and `common_image` | A prime modulus and admissible orders are the arithmetic input. Field powers represent the partition. Power one corresponds to exponent zero. `character_equiv` and `reflection_shift` give the generator interpretation. |
| §3 | `discrete_cover`, `count_of_area`, [Parameters](../RationalAnchors/Parameters.lean), `volume_proxy` | A finite count replaces the invocation of Minkowski. The identity for the continuous proxy is algebraic on rational parameters. It is separate from integer rounding and cost. |
| §4 | `unique_hit`, `fold_selected`, `wheel`, `proposal_bounds` and `epoch_invariant` | The phase uses Euclidean division for signed b. A wheel dividing d preserves primitive pairs. No assertion about a specific compiled band iterator is needed. |
| §5 | [Filters](../RationalAnchors/Filters.lean) | `fine_inside_coarse`, `split_masks`, `code6_spec` and `code6_surjective` prove containment, union and encoding. The physical queue must implement that union. |
| §6 | [Words](../RationalAnchors/Words.lean), [Montgomery](../RationalAnchors/Montgomery.lean) | Decoding and rank coverage, field length and witness bounds, packed order, guard products, low carry, Newton inversion and single reduction. Actual atomics, overflow guards, memory layout and synchronization remain implementation obligations. |
| §6.5 | `rectangle_bound` | Counts distinct scheduled pairs or one distinct representative per nonempty word. Bit packing, boundary visits and repeated completion work affect execution. No worst-case square-root runtime is inferred. |
| §8 | [Rounding](../RationalAnchors/Rounding.lean), [Oracle](../RationalAnchors/Oracle.lean), `rounding_exists` | A rational operation fixing zero must be at least as accurate as each representable point of a specified finite grid on [2⁻³⁶,2⁶⁸]. Ties may go either way. The model admits grid-valued functions. `estimate_error` proves the error bound from this hypothesis. Actual rounding, evaluation order and cast semantics are external. |
| §§7–9 and appendices | [Archived reproduction files](https://github.com/Vulkin-prog/rabung-atlas32/tree/2a11161d32efa50649173d3e77063a2fd763fd21/reproducibility/gpu_method) | Timings, counts, primality-testing literature, hardware specifications, compilation and past executions are evidence. The kernel does not certify these historical facts. |

The five numbered results are all represented. This scope leaves the performance model, finite archives and source-to-device correspondence in their proper evidentiary categories. No external result is introduced into Lean as a new axiom.
