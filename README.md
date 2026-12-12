# Flat explicit restricted isometries beyond the two-thirds exponent

[Research draft](output/pdf/explicit_rip.pdf) · [中文一页摘要](output/pdf/explicit_rip_zh.pdf) · [中文核查入口](EXPLICIT_RIP_RESULT.md) · [Two-file specification](formal/INDEPENDENT.md) · [Binary theorem](formal/NumericSolution.lean) · [Reproduction](formal/README.md)

For either prescribed dimension, the construction gives real flat unit
columns with \(n/M=\Theta((\log M)^{1/16})\). For every column set of
size at most \(\lceil M^{2/3+10^{-5}}\rceil\), the Euclidean operator
norm of its centered Gram matrix is \(O((\log M)^{-1/224})\). The
same distortion bound holds through the larger order
\(M^{640077/960100-o(1)}\). A single fixed matrix works for all
such supports and all complex coefficients.

The result addresses [Kümmerle and Mixon, Problem 9](https://arxiv.org/html/2611.14475v1#Thmtheorem9)
as an asymptotic construction. The parameters are far too large for
practical examples. The paper is a research draft for independent
checking and has not undergone external peer review.

## Shortest route through the argument

- To check Problem 9, read [RipStatement.lean](formal/RipStatement.lean)
  and [BitStatement.lean](formal/BitStatement.lean). They import only
  Mathlib and each other. The theorem
  [`ExplicitRIP.Statement.numeric_answer`](formal/NumericSolution.lean)
  proves `NumericGoal` without hypotheses. A fixed deterministic
  Turing machine accepts a column count and a query address. It returns
  dimensions, sparsity, the common dyadic exponent, individual signs and
  bits for any requested precision. Lean verifies the actual transitions,
  polynomial time, logarithmic space and strict \(2^{-p}\) error bound.
  This version uses \(\log\log M\) in the redundancy and distortion
  rates, with the same sparsity exponent. [BitSolution.lean](formal/BitSolution.lean)
  gives exact sign queries for either dimension prescription.
- The [main theorem](proof/construction.tex) and [resizing argument](proof/sizes.tex)
  give the faster rates above. Read the local and global operator
  estimates in the paper, or inspect
  [`ExplicitRIP.Statement.answer`](formal/RipSolution.lean) and
  the definition of `Guarantee`. Appendix F gives the bit algorithms,
  including \(Mn(\log M)^{O(1)}\) time to write all signs.
- The [direct algorithm](formal/BasicConstruction.lean) with the
  iterated logarithm rule and prescribed columns suffices for Problem 9.
  It returns exact dyadic entries. [Appendix F.4](proof/random_access.tex)
  gives the bit complexity argument. This version reproduces the reference
  signs. The Turing machines use a different frame search, and their
  RIP proof [applies the estimates to those actual signs](formal/WordFamily.lean).
  The sharper bit bounds in the paper are mathematical arguments.
- The [evidence guide](formal/README.md) distinguishes the aggregate
  Lean replay, the separately compiled proposition, the exported proof
  stream and finite arithmetic tests. The four `V3_*_AUDIT.md` files
  describe earlier drafts and identify the snapshots reviewed.

## Local checks

From this directory, with Python 3.10 or later, run

```sh
python formal/audit_evidence.py
python formal/test_audit.py
```

These offline checks verify receipt consistency and test the auditing
code. To run the mathematical proof checkers, follow the
[rebuild and replay instructions](formal/README.md#verification-routes).
The source archive contains the manuscript, PDF, Lean sources, drivers,
finite checks and verification logs. The proof and reference exports
are separate files named `explicit_rip.ndjson.gz` and
`explicit_rip_expected.ndjson.gz`. Rebuilding and exporting from source
requires neither file. A small alternative archive named
`explicit_rip_spec.zip` contains just the two specification modules,
tools and instructions for comparing and replaying the machine theorems.
It uses the same proof stream.

For finite examples, install NumPy and run `python -X utf8 check_rip.py`
with assertions enabled. The tests cover formulas, examples, and
parameter arithmetic. The asymptotic conclusion depends on the proofs.

To build the paper, run `pdflatex -halt-on-error explicit_rip.tex`
three times from this directory. The supplied PDF was built with MiKTeX.
For the one-page Chinese summary use `xelatex -halt-on-error explicit_rip_zh.tex`
twice. It uses Microsoft YaHei when available, with a Fandol fallback.
