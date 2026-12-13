# Lean formalization

[Repository](../README.md) · [Quick replay](../docs/README.md) · [Proof map](#where-the-proof-lives) · [Build from source](#rebuild-from-source) · [Evidence](#recorded-evidence)

The [paper](../docs/pdf/explicit_rip.pdf) gives the construction and
bit algorithms. Lean proves three theorems for binary Turing machines,
two for finite counter machines and one quantitative theorem naming
four reference functions.
All cover every column support up to the specified size, with arbitrary
complex coefficients. For the shortest independent proof check, see
[the two specification modules](INDEPENDENT.md).

## What to inspect first

1. [RipStatement.lean](RipStatement.lean) imports only Mathlib. Read
   `ExplicitRIP.Statement.matrix`, `delta`, `Guarantee` and `Dyadic`.
   The maximum runs over every set of at most $K$ columns, including
   the empty set. The matrix norm uses `Matrix.Norms.L2Operator`.
   The support of a vector is counted by its actual nonzero entries.
2. [BitStatement.lean](BitStatement.lean) specifies the exact transitions
   and resource bounds in Mathlib's `Turing.TM2` model. Start with
   [`ExplicitRIP.Statement.numeric_answer`](NumericSolution.lean).
   It proves `NumericGoal` without hypotheses, including the output bits
   for arbitrary requested precision. That theorem alone suffices for
   [Problem 9](https://arxiv.org/html/2611.14475v1#Thmtheorem9).
   [BitSolution.lean](BitSolution.lean) proves `BitGoal` for columns and
   `BitRowsGoal` for rows by explicit binary simulation of the counters.
3. [RipSolution.lean](RipSolution.lean) proves
   **`ExplicitRIP.Statement.answer`** without hypotheses. One positive
   constant works for four sign functions. The argument of each
   function fixes one dimension. No support, tolerance, random seed,
   asymptotic threshold or existence witness is supplied by the caller.
4. [BasicConstruction.lean](BasicConstruction.lean) proves
   **`ExplicitRIP.RipSize.Algorithm.Direct.direct_answer`** for a
   particularly simple prescribed-column implementation. Its
   `table_eq` identifies every output bit with `Slow.fromColumns`.
   Together with the bit argument in [Appendix F.4](../proof/random_access.tex),
   this one family suffices for [Problem 9](https://arxiv.org/html/2611.14475v1).
5. [ExplicitAlgorithm.lean](ExplicitAlgorithm.lean) gives `full_support`
   and `full_support_columns` at the requested ceiling. [ProblemNine.lean](ProblemNine.lean)
   states the dimension, ratio, distortion and exponent limits together.

The four programs named by `answer` are in `ExplicitRIP.RipSize.Algorithm`.

| Input | Program | Rate function $L(M)$ | Exact normalization |
| --- | --- | --- | --- |
| $M$ | `fromRows` | $\log M$ | $1/\sqrt M$ |
| $n$ | `fromColumns` | $\log M$ | $2^{-w}$, $M=4^w$ |
| $M$ | `Slow.fromRows` | $\log\log M$ | $1/\sqrt M$ |
| $n$ | `Slow.fromColumns` | $\log\log M$ | $2^{-w}$, $M=4^w$ |

The common conclusion is $n/M=\Theta(L(M)^{1/16})$ and
$\delta_{K}=O(L(M)^{-1/224})\to0$. The order satisfies, eventually,

```math
\begin{aligned}
 K &\ge \left\lceil M^{2/3+1/100000}\right\rceil,\\
 K^{960100} &\le M^{640077},\\
 \lim\frac{\log K}{\log M} &=\frac{640077}{960100}>\frac23 .
\end{aligned}
```

For either column prescription the exact dyadic representation holds
even at the small inputs. The rate and RIP assertions are asymptotic.
The sampler multiplier has 176,489 bits. Already $J\ge M_2$ requires
$j\ge4413$, which by itself does not guarantee the analytic bounds.
The tiny entry tests use an all-positive **base** fallback followed by
the outer Walsh operations. They do not exhibit the asymptotic phenomenon.

## Binary queries

All the machine theorems use $L=\log\circ\log$. Each fixes a program and exponent
before all requests. Inputs $(x,r,c)$ use zero-based indices $(i,j)$.

| $r,c$ | Prescribe $x=n$ | Prescribe $x=M$ |
| --- | --- | --- |
| $0,0$ | $M\le 4(n+1)$ | $n\le (M+1)^2$ |
| $0,1$ | $K$ | $K$ |
| $0,2$ | $w$ with $M=4^w$ | Unused |
| $i+1,j$ | Sign, with 1 positive | Sign, with 1 positive |

The binary machine reads each number most significant bit first,
followed by a separator. Zero has an empty digit string. A halted empty
answer denotes zero. The bounds in `BitGoal` and `BitRowsGoal` are
$(x+2)^a$ transitions per request, $(x+2)^{a+4}$ summed over the
required requests and $a\ell(x+2)$ symbols per stack at every
transition boundary, where $\ell$ denotes binary length. All other
state is finite. Two index counters suffice to stream the signs.

For prescribed columns `NumericGoal` extends the table by one address
range. Query $(n,4(n+1)+p+1,k)$ returns bit $k$ of the common
unsigned numerator at precision $p$, for $0\le k\le p$. In the
constructed program this bit is one exactly when $w+k=p$. The sign and these bits represent the entry
to absolute error strictly below $2^{-p}$. Both the time and space
bounds use $n+p$ for the extra requests. The total bound
$(n+p+2)^{a+4}$ counts all sign queries, three headers and $p+1$
magnitude queries, with a fresh start for each. The bit proof is in
[NumericDigits](NumericDigits.lean) and [NumericSolution](NumericSolution.lean).
For prescribed rows the sign and $M$ specify the exact value
$\pm1/\sqrt M$. The polynomial bit cost of division and square root
for numerical conversion in that case is a hand argument in
[Appendix F](../proof/random_access.tex).

### From bounded loops to binary transitions

* [WordFrameChoice](WordFrameChoice.lean) uses the least code among
  first-stage minimizers and the least complete second family satisfying
  the tests. [WordFamily](WordFamily.lean) proves `actual_entry`,
  `signs_rip` and `uniform` for those arrays. These signs may differ from
  the reference functions. [WordGuarantee](WordGuarantee.lean) and
  [WordRowsGuarantee](WordRowsGuarantee.lean) handle the resized matrices.
* [WordBounds](WordBounds.lean) proves $J^{100}\le\lfloor\log_2 x\rfloor$
  at positive levels. [WordFrameSizes](WordFrameSizes.lean) bounds the
  search spaces. [WordQuery](WordQuery.lean) and [WordRowsQuery](WordRowsQuery.lean)
  turn the header and sign requests into bounded programs.
* [CounterSimulation](CounterSimulation.lean) eliminates the arithmetic
  operations. [MinskyCompiler](MinskyCompiler.lean) compiles expressions
  to instructions with literal addresses, and [MinskyTableBounds](MinskyTableBounds.lean)
  proves uniqueness and register bounds. The formalization proves existence
  of the fixed tables. It does not print a complete RIP instruction table.
  [MachineSmoke](examples/MachineSmoke.lean) checks the compiler on
  14 small programs and 64 triples apiece.
* [MinskyFinite](MinskyFinite.lean) specifies the instruction table.
  [`machine_answer`](MinskySolution.lean) and
  [`machine_rows_answer`](WordRowsSolution.lean) prove
  [MachineGoal](MinskyStatement.lean) and [RowsGoal](MinskyRowsStatement.lean).
  After $v$ transitions each register is at most $\max(x,r,c)+v$.
* [BitProgram](BitProgram.lean) implements the simulator using one
  stack per register and one stack shared by input, scratch and output.
  [BitArithmetic](BitArithmetic.lean) verifies carry and borrow.
  [BitIO](BitIO.lean) verifies the complete input and output protocol.
  [BitSpace](BitSpace.lean) and [BitTrace](BitTrace.lean) account for
  the temporary stacks during every prefix. If a counter run has $t$
  steps and $B=\ell(x+r+c+t+2)$, [BitSimulation](BitSimulation.lean)
  gives at most $t(2B+5)+4B+5$ transitions and $16B$ symbols per
  stack. [BitConsequence](BitConsequence.lean) and
  [NumericCompiler](NumericCompiler.lean) specialize these bounds.
  [BitSmoke](examples/BitSmoke.lean) exercises 112 runs on four small
  machines. [NumericSmoke](examples/NumericSmoke.lean) includes 1,024
  integer checks of the error inequality after clearing denominators.

## Where the proof lives

| Manuscript step | Lean entry points |
| --- | --- |
| Cubic bias on affine spaces | [CubicTheorem](CubicTheorem.lean), [CubicModulation](CubicModulation.lean) |
| Entropic Marton and the signed Walsh inverse estimate | [AffineSlice](AffineSlice.lean), [WalshEnergy](WalshEnergy.lean), [LocalTheorem](LocalTheorem.lean) |
| Two samplers and the symmetric projections | [SlopeAlgorithmRates](SlopeAlgorithmRates.lean), [SlopeAlgorithm](SlopeAlgorithm.lean), [TracePencilRate](TracePencilRate.lean), [PencilAlgorithm](PencilAlgorithm.lean) |
| Deterministic frame choices and stored signs | [SignAlgorithmFrame](SignAlgorithmFrame.lean), [SignAlgorithmAccess](SignAlgorithmAccess.lean) |
| One plan for a whole support and comparison with real cross terms | [PlanExists](PlanExists.lean), [PlanPair](PlanPair.lean), [PlanMain](PlanMain.lean), [PlanTotal](PlanTotal.lean) |
| Actual tensor matrix and the Boolean entry map | [ExplicitRip](ExplicitRip.lean), [EntryAlgorithmBase](EntryAlgorithmBase.lean), [EntryAlgorithmData](EntryAlgorithmData.lean), [EntryAlgorithmFamily](EntryAlgorithmFamily.lean) |
| Resizing, ceiling, precision and limits | [BaseOrder](BaseOrder.lean), [EntryPrecision](EntryPrecision.lean), [GramLimits](GramLimits.lean), [KernelSchedule](KernelSchedule.lean) |
| Maximum over supports equals the least nonnegative energy constant | [RipGram](RipGram.lean), [RipGramEnergy](RipGramEnergy.lean) |
| Independent choices per class and Walsh copy | [BlocksFamily](BlocksFamily.lean) |
| Sparse null vectors and two ablations | [Kernel](Kernel.lean), [KernelAblation](KernelAblation.lean), [notes](KERNEL.md) |

[AffineSlice](AffineSlice.lean) applies `entropic_PFR_conjecture` from
the upstream [PFR project](https://github.com/teorth/pfr/tree/33488bffbe72da5f8939701e89d1ccc0d6954ce6).
The only external module prefixes used in these proofs are `Mathlib.`
and `PFR.Main`. Auxiliary existence arguments occur inside proofs of
correctness. The signs in `answer` come from the specific programs.

## Computation and scope

* [ReferenceField](ReferenceField.lean) and [ReferenceFieldCost](ReferenceFieldCost.lean)
  implement the binary rank test and preserve the first successful
  reduction. The charged coordinates and pivot inspections are bounded
  by $4s^3$ per candidate of degree $s$. [ReferenceSampler](ReferenceSampler.lean)
  proves equality of the prepared library.
* [BruteFrame](BruteFrame.lean) and [BruteFrameGrid](BruteFrameGrid.lean)
  count every completion, mask and lattice extension. The direct and
  histogram algorithms give the same sign arrays. [BasicEnumeration](BasicEnumeration.lean)
  bounds the combined search domains and sampler arithmetic calls by
  $M^3$ eventually for the slower schedule. The count is for specified
  shared searches. Each case still needs arithmetic and data movement.
* Appendix F.4 proves by hand that a sequential implementation needs
  $(M+n+p)^{O(1)}$ bit operations at requested precision $p$.
  For exact dyadic output the streaming implementation uses
  $O(\log n)$ work bits by recomputing entries of the intermediate
  tables. The saved-table counts concern a different implementation.
  Appendix F.3 accelerates the individual tests while retaining the
  reference choices. All signs can then be written in
  $Mn(\log M)^{O(1)}$ bit operations.
* For the sharper **single-entry** bounds in the paper the field
  algorithm of Appendix F.1 can choose different bases. It satisfies
  the same analytic conditions. Individual bits need not coincide.
  [Implementation details](IMPLEMENTATION_AUDIT.md) include a concrete
  example. See the [access](ACCESS_COST.md), [pencil](PENCIL_COST.md),
  [histogram](FRAME_COST.md) and [exhaustive frame](BRUTE_FRAME.md) notes.
* The fast tower algorithm, its single-entry bit cost and the sharp
  one-line classification of Appendix G are outside the formal claims.
  The classification has no role in the proof of the RIP bound.

## Verification routes

Run commands from the **parent of this directory**. Python 3.10 or
newer is sufficient. NumPy is used only by the optional finite checks.
For the rebuild, use Git, Lake and the official
[Lean 4.37.0-rc1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1).
Put the release `bin` directory first on `PATH` so that Lean, Lake and the
replay executables all come from that release. Use fresh output
directories for each run. The source checkout
is small compared with the compiler, imported libraries and proof stream.

| Component | Revision |
| --- | --- |
| Lean 4.37.0-rc1 | `0b77e12952ad39077d80d8bd6b66d601f225c321` |
| teorth/pfr | `33488bffbe72da5f8939701e89d1ccc0d6954ce6` |
| leanprover-community/mathlib4 | `b5247b08f113aa4b0a7e8d7eff83846c3a7c672b` |

### Check the files and the recorded results offline

```sh
python formal/verify.py --scan
python formal/audit_evidence.py
```

The first command scans the source graph. The second compares it with
the recorded hashes, logs and declaration list. Neither command replays
a proof. To repeat the separate finite checks with NumPy installed, run
`python -X utf8 checks/check_rip.py --report work/finite.json`.

### Rebuild from source

```sh
python formal/checkout.py --pfr work/pfr
python -u formal/verify.py --pfr work/pfr --out work/build --prepare --kernel --examples --jobs 4 --threads 2
```

`checkout.py` fetches the pinned PFR commit and all commits in its Lake
manifest. The initial `--prepare` uses the Mathlib cache and builds the
imports. Add `--no-cache` to skip the cache download. An existing build
directory can still supply previously generated objects. Omit `--prepare`
when reusing a prepared checkout.
Reduce `--jobs` on a memory-constrained machine.

The verifier checks revisions and tracked changes, isolates the local
modules, rejects import collisions, compiles with warnings treated as
errors, and checks the queried axioms in each module and again in
`AllProofs`. Each object is hashed as its compiler process finishes.
The verifier checks the complete object manifest both before and after
kernel replay and rejects extra objects or duplicate external module
names. The `--kernel` option runs `leanchecker --fresh` on this
aggregate and its imports, subject to Lean's replay rules for safe
declarations. A successful run writes
`work/build/report.json`. This uses Lean's own kernel. The separate
proof export below allows other implementations to inspect the terms.

For a separate check of the module graph, run the following from the
pinned PFR checkout. Use absolute paths for the script and the completed
build. This uses Lean's `--deps` header parser on every module and
compares the resolved imports with the simple headers used by the
build scheduler. A regression test adds a leading-space import on
standard input and requires the additional module to appear.

```sh
lake env python /path/to/formal/check_imports.py /path/to/work/build
```

### Export the catalog from the rebuild

```sh
python -u formal/check_export.py --catalog --build work/build --pfr work/pfr --file work/catalog.ndjson --out work/replay --threads 4
```

The catalog option is important. It selects every distinct local
`#print axioms` target, checks the complete source manifest against the
build and exports the targets and their transitive proof dependencies.
The exporter verifies the object hashes before and after exporting and
checks the upstream revisions again. It puts just the isolated object
directory ahead of the pinned imports.
The exporter also includes standard primitives needed by the checkers.
The [driver](tools/ExportList.lean) reads the target list from a file.
The default without `--catalog` selects a smaller set of earlier entry
points. The exported closure can contain fewer declarations than a
fresh replay of all imports.

The catalog build also compiles [Expected.lean](tools/Expected.lean).
It imports `BitStatement`, `MinskyRowsStatement` and `BaseOrder`. The resulting closure
contains 387 local modules, including the reference programs and earlier
mathematical results. It excludes `RipSolution`, `ProblemNine`,
`MinskySolution`, `WordRowsSolution`, `BitSolution` and `NumericSolution`.
The quantitative claim is put
in the argument type of an identity function. This prevents Lean from
lifting numeral instance proofs into auxiliary definitions inside a value.

[CompareStatement.lean](tools/CompareStatement.lean) reads the two
exports as data. It requires all six target theorems to be absent
from the reference. In the solution the type of `answer` must equal
both the domain and the codomain of `RipCheck.expected`. The types
of `machine_answer` and `machine_rows_answer` must be exactly
`MachineGoal` and `RowsGoal`. Likewise `bit_answer`, `bit_rows_answer` and
`numeric_answer` must have types `BitGoal`, `BitRowsGoal` and `NumericGoal`.
The comparator calls `Lake.Check.compareAt`
on the goal definitions, the constants used by the quantitative claim
and 33 primitives, following dependencies recursively. The replay
programs check the proof terms separately.

To recreate the combined reference in its own isolated build, run

```sh
python formal/verify.py --only BitStatement MinskyRowsStatement BaseOrder --pfr work/pfr --out work/refs --jobs 2 --threads 2
python formal/reference.py --build work/refs --pfr work/pfr --out work/combined
```

The output is `work/combined/expected/expected.ndjson`. The
[two-module procedure](INDEPENDENT.md) checks all three TM2 goals
without any of the program definitions. Its `--machines-only` command
omits `--catalog` and has no dependency on a full source list.
To test the comparator itself, use a Mathlib environment as in that
procedure and replace the paths in

```sh
lake env python /path/to/formal/test_comparison.py --file /path/to/proof.ndjson --expected /path/to/goal/expected/expected.ndjson --out /path/to/controls
```

The [controls](test_comparison.py) keep the proof fixed and separately
recompile changes to the support cutoff, sign, sparsity exponent, input
packet, time and space bounds, row prescription, bit weight, precision
address and strict error inequality. Each altered goal must be rejected
for a declaration mismatch. Use the two-module reference for this test.
To run several comparisons at once, append `--jobs 5`. The optional
`--positive` takes a previously successful machine-only replay report
for the same proof, goal, comparison tool and Lean release.

### Replay the supplied proof file without rebuilding

Place both gzip files in the directory containing this source tree's
top-level README or substitute their paths below. No PFR checkout or Mathlib installation
is needed for this route. Use the checker executables from the release.

```sh
python formal/audit_evidence.py --proof explicit_rip.ndjson.gz --extract work/proof.ndjson --goal explicit_rip_expected.ndjson.gz --extract-goal work/expected.ndjson
python -u formal/check_export.py --catalog --file work/proof.ndjson --expected work/expected.ndjson --out work/standalone --threads 4
```

For a shorter replay, append `--engines con-ron` to the second command.
Use `--bin PATH` if the release binaries are outside `PATH`. Full replay
runs `con-ron`, `con-leche`, `nanoda_bin`, `leanchecker-paranoid`,
`leanchecker` and `lean4lean` sequentially. These are six programs or
modes, with some shared implementations. An unavailable program causes
the requested run to fail. A standalone replay checks the supplied terms
and the names in the catalog. The supplied expected file is the separately
elaborated reference. To compare with a local build, substitute
`--expected work/replay/expected/expected.ndjson` using the previous
route. For a proof-only replay omit `--goal`, `--extract-goal` and
`--expected` together with the corresponding paths. Then the connection to this
particular proposition rests on matching the exact hash in the trusted
build report. Different builds need not serialize expressions in the
same order. Running `python formal/test_audit.py` exercises the parser,
object checks and success-message checks on small test inputs.

## Recorded evidence

The full Linux rebuild covered 548 modules and 61 executable guards.
The aggregate queried the axioms of 1,460 distinct declarations.
The proof stream contains 67,606 declaration records, of which
53,116 are theorem records. The [source export](evidence/catalog.json)
compared all six theorem statements and ran `con-ron`. A separate
[replay of the same bytes](evidence/engines.json) passed all six Linux
programs or modes. Some of these share implementations.

The [two-module reference on Windows](evidence/windows-machines.json)
and [its Linux counterpart](evidence/linux-machines.json) were built
from scratch and agree byte for byte. Both platforms compared the
three TM2 goals and ran `con-ron` on that basis, as recorded in the
[Windows](evidence/windows-spec-replay.json) and
[Linux](evidence/machines-replay.json) reports.
All ten separately recompiled [altered goals](evidence/negative.json)
were rejected. The [full module graph](evidence/build-imports.json)
and the two specification headers on [Windows](evidence/windows-imports.json)
and [Linux](evidence/linux-imports.json) were checked with Lean itself.

The [six-goal Windows export](evidence/windows-goal.json) also agrees
byte for byte with the Linux export. For that additional check,
[refresh_reference.py](refresh_reference.py) reused 386 unchanged
objects from an [isolated reference build](evidence/windows-build.json)
and compiled `BitStatement` and `Expected` afresh. The Windows
[full comparison and replay](evidence/windows-replay.json) used the
same proof and six-goal files. The reader must still judge whether
the specification expresses Problem 9.

The [source build](evidence/rebuild.json), [aggregate](evidence/AllProofs.lean),
[axiom output](evidence/axioms.log), [kernel log](evidence/kernel.log),
[proposition comparison](evidence/comparison.log),
[catalog replay](evidence/catalog.json), [per-program logs](evidence/replay/),
[finite results](evidence/finite.json) and [file hashes](evidence/files.json)
are included. Only `propext`, `Classical.choice` and `Quot.sound` are
permitted in the queried dependencies. The source fingerprint is the
SHA-256 of the sorted JSON object mapping module stems to their
UTF-8, LF-normalized SHA-256 hashes, computed using Python's default
`json.dumps(..., sort_keys=True)` separators. Examples, drivers and
manuscript files are hashed separately.
