# Revised manuscript

The PDF and its single TeX source form a revision of [Brice Pouly’s article](https://doi.org/10.5281/zenodo.23338707). This revision is distributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The original licence, article title, DOI, file digests and dates are recorded in [the source record](../docs/source.json). The bibliography and vector figure are inline.

The [revision notes](../docs/findings.md), [bibliographic checks](../docs/bibliography.md) and [critical review](../docs/counter-review.md) distinguish the new arguments from the historical experiments. The mathematical snapshot is the Git commit named in §9. Its Lean files are unchanged here.

To build from this directory, use

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error GPU_METHOD_EN.tex
```

This document was prepared for review on 14 December 2026. A new journal, Zenodo or Palomar publication is not implied by this working copy.
