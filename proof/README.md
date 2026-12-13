# Manuscript sources

[Paper · 37 pages](../docs/pdf/explicit_rip.pdf) · [中文摘要 · 1 页](../docs/pdf/explicit_rip_zh.pdf) · [Lean proof map](../formal/README.md#where-the-proof-lives) · [Verification](../docs/README.md)

## Build the PDFs

Run from the **repository root**. The input files use paths beginning with `proof/`. Make the output directory first so a rebuild leaves the distributed PDFs untouched.

```sh
python -c "from pathlib import Path; Path('work/pdf').mkdir(parents=True, exist_ok=True)"
pdflatex -halt-on-error -output-directory=work/pdf proof/explicit_rip.tex
pdflatex -halt-on-error -output-directory=work/pdf proof/explicit_rip.tex
pdflatex -halt-on-error -output-directory=work/pdf proof/explicit_rip.tex
xelatex -halt-on-error -output-directory=work/pdf proof/explicit_rip_zh.tex
xelatex -halt-on-error -output-directory=work/pdf proof/explicit_rip_zh.tex
```

The [English manuscript](explicit_rip.tex) uses pdfLaTeX. The [Chinese overview](explicit_rip_zh.tex) uses XeLaTeX with Microsoft YaHei when available and Fandol otherwise. The distributed versions were built with MiKTeX. Metadata, fonts and package versions can affect the bytes of a new PDF.

## Reading order

| Paper | Argument | Sources |
| --- | --- | --- |
| 1–2 | Main theorem, dimensions, columns and failure cases | [Construction](construction.tex) |
| 3 | Cross matrices, small blocks and line lists | [Geometry](geometry.tex) |
| 4 | Sum the estimates on a common support | [Assembly](assembly.tex) |
| 5 | Prescribe either dimension and recover the exponent | [Sizes](sizes.tex) |
| A–B | Cubic bias, affine concentration and signed cancellation | [Affine maps](affine.tex) · [Walsh inversion](walsh.tex) |
| C–D | Two samplers and the symmetric interpolation | [Slopes](samplers.tex) · [Sum and quotient](pencils.tex) · [Interpolation](interpolation.tex) |
| E | Auxiliary sign frame and deterministic choices | [Frame](frame.tex) · [Tests](frame_tests.tex) |
| F | Entry computation, register machines and binary simulation | [Algorithms](random_access.tex) |
| G | A sharp support bound for the specified single-line family | [Support](support.tex) |
| H | Formal statements and scope | [Verification](verification.tex) · [References](references.tex) |
