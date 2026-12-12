# Checking explicit RIP using two specification modules

These two Lean sources describe the requested output and the computation
model. They import only Mathlib and each other. The proof is supplied as
data in the separate file `explicit_rip.ndjson.gz`. This check needs no
construction source, PFR checkout, saved reference export or project
object files. Use a trusted Lean release and Mathlib installation.

## What to read

1. [RipStatement.lean](RipStatement.lean) defines the normalized sign
   matrix, the maximum over all supports and the energy bound for every
   sparse complex vector. `Guarantee` concerns the same matrix throughout.
2. [BitStatement.lean](BitStatement.lean) uses Mathlib's `Turing.TM2`.
   One stack initially holds the binary input packet and eventually
   holds the binary answer. The number of stacks, labels and local
   states is finite. `Executes` requires a halted configuration reached by
   actual steps and bounds each stack after every prefix of the run.
   `BitGoal` prescribes the number of columns and `BitRowsGoal` the number
   of rows. `NumericGoal` includes the precision queries as well.

The conclusions apply to all sufficiently large inputs. They give
\(M/n\to0\), \(\delta_K\to0\) and
\(K=M^{640077/960100-o(1)}\). Eventually
\(K\ge\lceil M^{2/3+1/100000}\rceil\). The programs and their polynomial
exponents are fixed before the dimension is specified. If \(x\) is the
supplied dimension then every header and sign address is polynomially
bounded in \(x\). Each such query takes at most \((x+2)^a\) transitions and
\(a\ell(x+2)\) symbols per stack, with \(\ell\) the binary length.
For prescribed columns, \(M=4^w\), so the dimension, exponent and signs give the exact
entries \(\pm2^{-w}\). This case alone suffices for
[Kümmerle and Mixon, Problem 9](https://arxiv.org/html/2611.14475v1#Thmtheorem9).

To check the precision requirement directly, read `NumericGoal`. The
query \((n,i+1,j)\) supplies the sign for row \(i\) and column \(j\),
indexed from zero. The \(p+1\) queries \((n,4(n+1)+p+1,k)\), \(0\le k\le p\),
give the bits of a common magnitude numerator with denominator \(2^p\).
The addresses are disjoint. The sign and those bits must approximate
the corresponding entry with error strictly below \(2^{-p}\), for
every \(n,p,i,j\). For the additional queries the time and stack bounds
use \(n+p\) in place of \(x\). The sum of the bounds over all requests,
including the three headers, is at most \((n+p+2)^{a+4}\).

## Independent check

Use Python 3.10 or later and the official
[Lean 4.37.0-rc1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1),
commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. Put the actual
release `bin` directory first on `PATH`. The scripts use only Python's
standard library. All output directories must be fresh.

In a Mathlib checkout at commit `b5247b08f113aa4b0a7e8d7eff83846c3a7c672b`,
prepare the imports if needed. Here `/path/to/spec` means the directory
containing these two modules. Replace it and `/path/to/work` with
absolute paths.

```sh
lake exe cache get Mathlib.Analysis.CStarAlgebra.Matrix Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Data.Fintype.Powerset Mathlib.Data.Nat.Sqrt Mathlib.Computability.TuringMachine.StackTuringMachine Mathlib.Data.Nat.Size
lake env python /path/to/spec/reference.py --out /path/to/work/goal
lake env python /path/to/spec/check_imports.py /path/to/work/goal
```

The second command also works in the prepared PFR checkout used by the
full source build. Only the six direct Mathlib imports are needed. The
script compiles the two files in a new directory and exports
the three goal definitions, 33 primitives and their dependencies.
The third command asks the same Lean binary to parse both headers
with `--deps`. Apart from implicit `Init` imports, only the six Mathlib
modules listed above and the local `RipStatement` are allowed.
It also checks that Lean sees an extra indented import in a control.
The build scheduler's line-oriented import scan alone would miss
such an edit. As usual, trust the local Lean release and library,
and inspect the two sources before compiling them.

Place `explicit_rip.ndjson.gz` in an empty working directory, change to
that directory and run

```sh
python -m gzip -d explicit_rip.ndjson.gz
python /path/to/spec/check_export.py --file explicit_rip.ndjson --out replay --machines-only --expected /path/to/work/goal/expected/expected.ndjson --sha256 534aeefbcbeb4d3245ba70e4d607d2be70a84804e97153d15eabf1581397b3d6 --engines con-ron
```

The comparison requires `bit_answer`, `bit_rows_answer` and `numeric_answer`
in `ExplicitRIP.Statement` to have precisely the three goal types.
[CompareStatement.lean](tools/CompareStatement.lean) also
compares the underlying constants recursively, including the matrix,
support count and machine semantics. The original proof stream is parsed
as data, restricted to the three standard axioms, and passed to `con-ron`
in verified mode. Inspect `replay/comparison.log`, `replay/con-ron.log`
and the final `PASS` in `replay/report.json`. The comparison on its own
does not validate a proof. Omit `--engines con-ron` for all six replay modes.

The small specification archive includes `hashes.json` for matching the
release files. Its `proof_sha256` is the raw hash used above. For your own
proof export substitute its hash. Always use your locally generated
reference to check the intended proposition. The file named
`explicit_rip_expected.ndjson.gz` supplied with the full release
belongs to the larger six-theorem check. A fresh reference export may serialize declarations in
a different order. The comparison works on parsed terms. This procedure
checks the three Turing machine theorems. The full source kit also
compares the two counter machine theorems and the quantitative
theorem naming four reference programs.
