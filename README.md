![Explicit RIP beyond the two-thirds exponent. A pair of Walsh bases with five columns highlighted.](docs/assets/walsh.svg)

<p align="center">
  <a href="docs/pdf/explicit_rip.pdf"><strong>Read the paper</strong></a> &nbsp;·&nbsp;
  <a href="EXPLICIT_RIP_RESULT.md">中文导读</a> &nbsp;·&nbsp;
  <a href="docs/pdf/explicit_rip_zh.pdf">一页摘要</a> &nbsp;·&nbsp;
  <a href="docs/README.md"><strong>Reproduce</strong></a> &nbsp;·&nbsp;
  <a href="https://github.com/QinXi-ai/explicit-rip/releases/tag/verification-2026-12-13">Downloads</a> &nbsp;·&nbsp;
  <a href="https://github.com/QinXi-ai/explicit-rip/actions/workflows/verify.yml">CI logs</a>
</p>

## Flat explicit restricted isometries

Can a **single deterministic sign matrix** preserve the energy of every sparse vector beyond the two-thirds exponent? This research draft addresses [Problem 9 of Kümmerle and Mixon](https://arxiv.org/html/2611.14475v1#Thmtheorem9). The matrix is fixed before anyone chooses the support or the complex coefficients.

Prescribe either the row count $M$ or the column count $n$. The construction gives a matrix with entries $\pm 1/\sqrt{M}$. For all sufficiently large inputs, its sparsity, redundancy and worst-case distortion satisfy

```math
\begin{aligned}
k &= \left\lceil M^{2/3+10^{-5}}\right\rceil, \\
\frac{n}{M} &= \Theta\bigl((\log M)^{1/16}\bigr), \\
\delta_k &= O\bigl((\log M)^{-1/224}\bigr).
\end{aligned}
```

The same distortion estimate holds through order $M^{640077/960100-o(1)}$. The [dimension calculation](proof/sizes.tex) gives the exact exponent. The constants are too large for practical matrix sizes. The manuscript has not undergone external peer review.

## Verify the result

Clone the repository and run the offline audit with Python 3.10 or later. This checks the source hashes, saved verification records and audit code using only the standard library.

```sh
git clone https://github.com/QinXi-ai/explicit-rip.git
cd explicit-rip
python reproduce.py
```

**To check proof terms**, install the [official Lean 4.37.0-rc1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1) and put its `bin` directory on your path. The next command downloads two pinned exports, checks their hashes, compares six theorem statements and runs `con-ron`.

```sh
python reproduce.py --replay
```

| What would you like to check? | Start here |
| --- | --- |
| Read the argument and rebuild the PDFs | [Section guide and TeX sources](proof/README.md) |
| Inspect the mathematical definition and the machine model | [RipStatement](formal/RipStatement.lean) · [BitStatement](formal/BitStatement.lean) |
| Generate a fresh reference from just those two files | [Independent check](formal/INDEPENDENT.md) |
| Compile all 548 project modules and replay the kernel | [Pinned source build](formal/README.md#rebuild-from-source) |
| Repeat nine finite tests with NumPy | [Finite checks](checks/README.md) |
| Inspect the saved outputs and checker versions | [Evidence guide](formal/README.md#recorded-evidence) · [Release checksums](docs/SHA256SUMS.txt) |

## Where the exponent comes from

At the base scales, the row count is $q^3T^{1+o(1)}$ with $q=T^{3200}$. Modulation lets each point carry a full orthogonal family of signs. The estimate holds for **every** support of size up to $q^2T^{0.77}$. The gain comes from $0.77>2/3$.

| Step | Manuscript | Lean entry point |
| --- | --- | --- |
| Retain cancellation in signed Walsh blocks | [Cubic bias](proof/affine.tex) · [Walsh estimate](proof/walsh.tex) | [LocalTheorem](formal/LocalTheorem.lean) |
| Control the large blocks on the same support | [Geometry](proof/geometry.tex) · [Samplers](proof/samplers.tex) | [PlanExists](formal/PlanExists.lean) |
| Sum the operator bounds and prescribe a dimension | [Assembly](proof/assembly.tex) · [Resizing](proof/sizes.tex) | [PlanTotal](formal/PlanTotal.lean) · [RipSolution](formal/RipSolution.lean) |

[`ExplicitRIP.Statement.answer`](formal/RipSolution.lean) gives the quantitative guarantee. [`ExplicitRIP.Statement.numeric_answer`](formal/NumericSolution.lean) covers a fixed binary Turing machine with polynomial time, logarithmic space and strict error below $2^{-p}$ at every requested precision. The machine version uses $\log\log M$ in the rates and keeps the same sparsity exponent. [Appendix F](proof/random_access.tex) gives the sharper bit costs by hand.

## Verification snapshot

[![Verify the evidence, finite checks and proof replay on main](https://github.com/QinXi-ai/explicit-rip/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/QinXi-ai/explicit-rip/actions/workflows/verify.yml)

The [13 December 2026 release](https://github.com/QinXi-ai/explicit-rip/releases/tag/verification-2026-12-13) preserves the original source layout, both PDFs, the proof and reference exports, and the verification records. The [complete bundle](https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/explicit_rip_bundle.zip) is 126 MiB. For the reorganized source tree, use the commands above.

[1,460 axiom queries](formal/evidence/axioms.log) · [67,606 exported declarations](formal/evidence/catalog.json) · [Six replay modes](formal/evidence/engines.json) · [Ten altered specifications rejected](formal/evidence/negative.json)
