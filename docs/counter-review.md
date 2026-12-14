# Critical review before submission

This is an adversarial self-review by the AI assistant responsible for the formalization. It is not independent peer review. The compared texts are [Zenodo 23338707](https://doi.org/10.5281/zenodo.23338707) and [the revised manuscript](../paper/GPU_METHOD_EN.pdf). The mathematical revision is `5724ff96a805e42b047efc98a82de13de63eb10c`.

## Mathematical checks

| Location and objection | Consequence and evidence | Disposition and regression check |
|---|---|---|
| §2.2, can zero pass the root test? | For m > 1, every tested power of zero differs from 1. A list of inequalities alone cannot certify exact order. | Explicitly restrict the trial to nonzero a, prove necessity of the prime-divisor tests via the order, and provide existence. Checked by `root_test`, `root_exists` and `orders_fit`. |
| §3, is the count valid for odd R or an empty row? | A negative row length or an incorrectly rounded median would make the bound unsound. | Use the positive part before summation. The exact deviation sum is m(R−m) for both parities. The kernel checks the strict collision count. The original proof remains in the paper. |
| §3, can the proposed radius be improved further? | The sufficient condition need not be optimal in general. One example cannot prove uniform optimality. | Restrict sharpness to p = 101, Q = 5, D = 4. Every start is covered, while 38 forces 25. `radius_101` tests both quantifier directions. No general optimality or timing claim. |
| §4.1, does the improved cover still fit the fold without HD ≤ 2B? | The old global span argument alone would no longer suffice. A primitive pair can contain zero for d = 1. | Use b−(t−1)d ≥ −b for each folded candidate. Keep the explicit zero exclusion and the ordinary-domain check. See `fold_selected` and `scheduled_anchor`. |
| §§4.3–4.4, can a stronger screen kill the last witness? | Screening at the profile bound can exceed the geometric length. The denominator determines the epoch, so choosing the epoch first would be circular. | First cover at Q, then choose the phase. Clamp a longer placement inside each maximum. Verify every tie before reduction. `exact_profile` constructs the output and `example_execution` realizes both lengths on the example. |
| §5, why is a fine candidate safe inside a coarse completion? | Intersecting the masks loses coarse-only runs. The pattern 0,3,0 is a counterexample. | `coarse_only`, `fine_inside_coarse` and `split_masks` check the separating pattern, containment and disjoint routing. Physical queue correctness is an explicit assumption. |
| §8.1, is the floating-point estimate assumed? | An exact-integer remainder proof alone could hide the difficult step. Products can exceed 64 bits. | Prove nearest-grid error, then bound all three roundings, then reconstruct the small signed remainder from two wrapped products. `rounding_exists` checks consistency. Actual compiler and signed-conversion semantics remain explicit. |

## Source correspondence and presentation

| Location and objection | Evidence and consequence | Action and result |
|---|---|---|
| §4.2, are all placements tested in the timed code? | Public calls pass 1. A separate wheel setting contains the number 4. Two mismatch positions distinguish the tests. | Corrected the description, kept the alternative and its guard, added both paths to the explanation and cited the calls. See the [evidence and counterexample](findings.md). |
| §§6–7, does fewer table entries imply a faster worker? | Completion cost and memory pressure may go up. Historical and batch baselines have different observables and timing boundaries. | Keep each timing denominator and all original cohorts. Correct the short-pattern discussion to distinguish the historical three-output adapter from the later four-output comparison. The [offline replay](empirical-replay.json) matches every checked table entry. |
| §§7–9, can one claim a fresh GPU replication? | The available source extracts are partial. A CPU check of stored values cannot confirm a kernel execution. | Keep measured and formal claims separate, include the [CPU checks](bridges.json) and expose the access limits of the full packet. New CUDA executions total zero. |
| Opening and references, which result should a reader follow? | A four-output list alone does not explain why a tie matters. The short ANTS text cannot support the detailed ePrint appendix citation. | Start with the tie at 19 and 76. Revisit it in §3. Separate the three Kostić-related texts and add a recent template search. See [bibliographic review](bibliography.md). |
| Public edition and links | A stale header, overloaded date or inaccessible upstream URL could obscure the actual source revision. | Use a short title block, keep the exact Lean hash in §9, retain the two upstream identifiers as text and link the public snapshot. The final [PDF audit](pdf-audit.json) records destinations and page checks. |

## Reproduction and limits

The Lean revision was rebuilt from a clean project directory with only cached pinned dependencies shared. All six local verifiers accepted the solution for the eleven compared theorems. All 140 public theorems and definitions were audited. The local Verso build found all eleven theorem names. The statement file is independent of the proof library. Registry-side tools, editorial review and any author approvals remain separate.

The empirical checks used the public atlas commit `2a11161d32efa50649173d3e77063a2fd763fd21`. In a separate directory, copy `scripts/verify_gpu_method.py` and `reproducibility/gpu_method/` from that commit and place the current `paper/GPU_METHOD_EN.tex` at the same relative path. Run

```sh
python3 -B scripts/verify_gpu_method.py --report empirical-replay.json
python3 -B reproducibility/gpu_method/check_source_bridges.py --report bridges.json
```

The checks verify 34 imported files, the historical scanner prefix, two sets of timing tables and counts for 6,144 primes with 20,512 admissible profiles. The host checks cover 254 policy inputs per worker and 2,740 scalar oracle cases. The additional 2,048 earlier inputs are kept separate. None of these checks replays the full hardware study.

The human decision before release concerns scope and attribution. In particular, verify that the mode distinction, new finite argument and recorded AI roles match the intended article. The inaccessible historical details are flagged in the bibliography review. No timing is attributed to the finite criterion.
