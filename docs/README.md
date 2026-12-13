# Reproducing the explicit RIP result

[Home](../README.md) · [Paper](pdf/explicit_rip.pdf) · [中文导读](../EXPLICIT_RIP_RESULT.md) · [Lean guide](../formal/README.md) · [Release](https://github.com/QinXi-ai/explicit-rip/releases/tag/verification-2026-12-13)

Choose the check that matches your question. Run the commands from the root of a **current clone**. Replace `python` with `python3` where needed. The original release ZIPs use their own layout and instructions.

| Question | Inputs | What a pass establishes |
| --- | --- | --- |
| Do the files match the records? | Python 3.10+ | The local sources, saved reports and checksums agree. |
| Do the finite examples work? | Python and NumPy | Nine tests of small instances and parameter arithmetic pass. |
| Are the exported terms accepted? | Python, Lean 4.37.0-rc1, two exports | Six statements agree with the supplied reference and `con-ron` accepts the proof stream. |
| Can I replace that reference? | Lean, pinned Mathlib, two local specifications and the proof | Three binary machine theorems match a reference you build yourself. |
| Can I start from the sources? | Lean, Lake, Git and the pinned dependencies | The project compiles in isolation and the aggregate is replayed by Lean's kernel. |

## 1. Offline audit

```sh
python reproduce.py
```

The [auditor](../formal/audit_evidence.py) checks the Lean source fingerprint, imports, declaration list, axiom reports, comparison records, negative controls, finite checks and PDFs. The [regression tests](../formal/test_audit.py) include deliberately malformed input. Expect `PASS: offline checks complete`. This route runs no mathematical proof checker.

For [finite examples](../checks/README.md), install NumPy in your own environment, enable assertions and run

```sh
python -m pip install numpy
python reproduce.py --finite
```

## 2. Replay the published proof

Download [Lean 4.37.0-rc1](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1) for your platform. Use the actual distribution's `bin` directory so that both `lean` and `con-ron` come from it. The driver checks the Lean commit. With that directory first on `PATH`, run

```sh
python reproduce.py --replay
```

Alternatively pass `--bin /absolute/path/to/lean/bin`. This route uses neither PFR nor a local Mathlib checkout. It checks both compressed and uncompressed SHA-256 values, compares the six declarations and invokes `con-ron`. The two downloads total about 124 MiB. Allow about 1 GiB for cached and temporary files in addition to the Lean installation.

Each run prints its own directory under `work/replay-*/`. Inspect `check/report.json`, `check/comparison.log` and `check/con-ron.log` there. Look for `status: PASS` in the report, `comparison_scope: all` and success for `con-ron`. The expanded streams are temporary.

Downloads report progress every 16 MiB and restart up to twice on transient connection errors. Each verified file is cached in `work/downloads/` and checked again on reuse. If the network remains slow, use the direct links below and point `--exports` at the folder containing both files. On checksum failure, inspect the named file and replace it from the pinned release.

### Working offline with downloaded exports

Put these two files into one folder, keeping the filenames intact.

- [explicit_rip.ndjson.gz](https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/explicit_rip.ndjson.gz) contains the proof terms.
- [explicit_rip_expected.ndjson.gz](https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/explicit_rip_expected.ndjson.gz) contains the separately compiled reference for all six conclusions.

```sh
python reproduce.py --exports /path/to/downloads
python reproduce.py --replay --exports /path/to/downloads
```

The first command checks the files without Lean. The second also runs the proof checker. For a manual run with all six checker modes see [standalone replay](../formal/README.md#replay-the-supplied-proof-file-without-rebuilding). Some modes share implementations.

## 3. Inspect the claim independently

Start with [RipStatement.lean](../formal/RipStatement.lean) and [BitStatement.lean](../formal/BitStatement.lean). The first defines the matrix, its maximum distortion over supports and the energy estimate. The second defines the input, output and resource bounds for a fixed machine. Decide whether these definitions express the problem you want to check.

For a fresh three-goal reference, use the [small specification kit](https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/explicit_rip_spec.zip) and the proof stream above. Follow the [two-module procedure](../formal/INDEPENDENT.md#independent-check) in a pinned Mathlib checkout. This route builds its own reference. Keep the six-goal reference separate.

To regenerate both exports from scratch, start with the [pinned source build](../formal/README.md#rebuild-from-source), then [export the catalog](../formal/README.md#export-the-catalog-from-the-rebuild). The full route imports the entropy theorem from [teorth/pfr](https://github.com/teorth/pfr/tree/33488bffbe72da5f8939701e89d1ccc0d6954ce6). Use fresh output directories for each build. The [Lean guide](../formal/README.md#verification-routes) records all three upstream revisions.

## 4. Match a version

The [verification tag](https://github.com/QinXi-ai/explicit-rip/tree/verification-2026-12-13) preserves the original tree. The [bundle](https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/explicit_rip_bundle.zip) contains that source snapshot, both exports, the specification kit and an internal checksum list. The [seven release checksums](SHA256SUMS.txt) use the filenames as downloaded from GitHub. GitHub's generated source archives are separate downloads.

The current tree groups PDFs in [docs/pdf](pdf/), manuscript sources in [proof](../proof/README.md), examples in [checks](../checks/README.md) and the proof in [formal](../formal/README.md). Its finite-test report and ancillary file manifest reflect that layout. The project Lean modules, proof export, reference export and PDFs match the original snapshot.

To reproduce the small specification kit directly from a current clone, use a new output path. The packager retains the original README's inline TeX delimiters for this ZIP. Compare the printed SHA-256 with the `explicit_rip_spec.zip` entry in [SHA256SUMS.txt](SHA256SUMS.txt).

```sh
python formal/archive.py --machines --out work/explicit_rip_spec.zip
```

The [earlier audit notes](audits/README.md) identify the drafts they cover. The current [verification records](../formal/README.md#recorded-evidence) document the later builds.

The banner illustrates the sign pattern of two Walsh bases of order 16. The second basis flips rows according to the binary inner product of the two halves of each row index. Gold marks five selected columns. The illustration shows how a support selects columns, without claiming a small instance of the asymptotic result.
