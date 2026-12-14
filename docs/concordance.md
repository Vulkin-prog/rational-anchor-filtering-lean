# Source concordance

Brice Pouly, [Certified rational-anchor filtering for exact GPU scans of power-residue runs](https://doi.org/10.5281/zenodo.23338707). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 5 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `GPU_METHOD_EN.pdf`


### `rabung_gpu_method_v1_publication/paper/GPU_METHOD_EN.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 3.1 | 4 | 256–267 | `Integer coverage certificate` |
| Lemma 4.1 | 6 | 370–387 | `Symmetric anchor schedule` |
| Lemma 4.2 | 7 | 457–464 | `Bilateral rejection` |
| Theorem 4.3 | 8 | 513–531 | `Exactness on successful termination` |
| Lemma 8.1 | 16 | 1009–1013 | `Corrected reciprocal quotient` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
