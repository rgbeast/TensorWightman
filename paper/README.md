# Tensor Wightman reconstruction and determination from reflected data in Lean

**Grigory I. Rubtsov** · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673) · 28 December 2026

[Read the paper](../paper.pdf) · [Release v1.0.0](https://github.com/rgbeast/TensorWightman/releases/tag/v1.0.0) · [Citation](../CITATION.cff)

The article presents the mathematical arguments and links each group of results to the corresponding Lean statements and proofs. The tag in those links identifies the source revision used by the paper.

| Sections | Subject | Sources |
| --- | --- | --- |
| 1–2 | Scope, related work, mixed distributions and common invariant domains | [Introduction](introduction.tex), [Reconstruction](reconstruction.tex) |
| 3–4 | One-ray boundary, spectral support, reflected readings, positivity and compatibility of subsystems | [Tubes](tubes.tex), [Reflection](reflection.tex) |
| 5–6 | Fixed test profiles, Borel projections, energy graph and gap tests | [Local data](probes.tex), [Energy](energy.tex) |
| 7–8 | Noisy measurements, increasing truncations and existence from constraints | [Limits](limits.tex), [Existence](existence.tex) |
| 9–10 | Comparison with scalar Wightman records, formal verification and limits of the result | [Scalar](scalar.tex), [Verification](verification.tex) |
| Bibliography | Classical results, related formalizations and original sources | [References](references.tex) |

## Build the PDF

Use a POSIX shell, Python 3.10 or later and XeLaTeX. The release PDF was typeset with TeX Live 2025, TeX Gyre Pagella, TeX Gyre Pagella Math, Lato and DejaVu Sans Mono. The package list is in [main.tex](main.tex). No BibTeX, Lean installation, external source tree or network access is needed for typesetting.

From the repository root run

```sh
./paper/build.sh
```

The [build script](build.sh) runs [links.py](links.py) over the article and the included Lean sources. It checks the citation keys, resolves module and declaration names to line numbers at `v1.0.0` and generates the link definitions before running XeLaTeX three times. The script checks the final diagnostics and writes `paper.pdf` at the repository root. Intermediate files stay under `.work/paper`. PDF bytes can vary with the TeX engine and fonts.

To check the formal proofs themselves, see [library verification](../verification/README.md) and the optional [scalar comparison](../comparison/README.md).
