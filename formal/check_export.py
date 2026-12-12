"""Export and recheck the public results with their proof terms.

Use --build DIR to generate an export from a successful verify.py run.
The same file can also be checked standalone, including on a second host.
Only the Python standard library and the Lean 4.37.0-rc1 release are needed
for a standalone replay. With --catalog, additionally check that every
queried declaration from the local sources is present. A catalog build
also compares the six conclusion types and their dependencies with
separately elaborated goals. See README.md for the distinction between
checking a file and binding it to a source tree.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

MODULES = ["ProblemNine", "BlocksFamily", "Kernel"]
ROOTS = [
    "ExplicitRIP.RipSize.Algorithm.problem_nine",
    "ExplicitRIP.RipSize.Algorithm.full_support",
    "ExplicitRIP.RipSize.Algorithm.full_support_columns",
    "ExplicitRIP.RipSize.Algorithm.explicit_families",
    "ExplicitRIP.RipSize.Algorithm.target_vanishes",
    "ExplicitRIP.RipSize.Algorithm.support_eq",
    "ExplicitRIP.RipSize.Algorithm.approximate_error",
    "ExplicitRIP.gramDelta_isLeast",
    "ExplicitRIP.RipSize.Blocks.all_classes",
    "ExplicitRIP.RipSize.Algorithm.main_obstruction",
    "ExplicitRIP.RipSize.Algorithm.slow_obstruction"
]
MACHINE_THEOREMS = [
    "ExplicitRIP.Statement.bit_answer",
    "ExplicitRIP.Statement.bit_rows_answer",
    "ExplicitRIP.Statement.numeric_answer",
]
COUNTER_THEOREMS = [
    "ExplicitRIP.Statement.machine_answer",
    "ExplicitRIP.Statement.machine_rows_answer",
]
EXTRA_THEOREMS = [
    "ExplicitRIP.Statement.answer",
    *COUNTER_THEOREMS,
    *MACHINE_THEOREMS,
    "ExplicitRIP.Tape.simulation",
    "ExplicitRIP.Tape.simulation_cost",
    "ExplicitRIP.Statement.approximation_error",
    "ExplicitRIP.Bounded.ternary",
    "ExplicitRIP.Statement.machine_program",
    "ExplicitRIP.Statement.machine_rows_program",
    "ExplicitRIP.Bounded.Construction.guarantee",
    "ExplicitRIP.Bounded.Construction.rowGuarantee",
    "ExplicitRIP.Bounded.Counter.compile_linear",
    "ExplicitRIP.Bounded.FiniteMachine.outputs_unique",
    "ExplicitRIP.Statement.delta_eq",
    "ExplicitRIP.RipSize.Algorithm.Direct.direct_answer",
    "ExplicitRIP.RipSize.Algorithm.Enumeration.selected",
    "ExplicitRIP.RipSize.Algorithm.Binary.Reference.reduction_cost",
    "ExplicitRIP.RipSize.Algorithm.BruteFrame.selected_setup",
    "ExplicitRIP.Slope.Algorithm.preparedLibrary_eq",
    "ExplicitRIP.RipSize.Data.fixedColor_no_rip",
    "ExplicitRIP.RipSize.Data.sharedColumn_no_rip",
]
TOOLS = Path(__file__).resolve().parent / "tools"
DRIVER = TOOLS / "ExportList.lean"
PROPOSITION = TOOLS / "Expected.lean"
COMPARATOR = TOOLS / "CompareStatement.lean"
SPEC_MODULES = {"RipStatement", "BitStatement"}
SPEC_IMPORTS = ["BitStatement", "MinskyRowsStatement", "BaseOrder"]
GOALS = ["ExplicitRIP.Statement.BitGoal", "ExplicitRIP.Statement.BitRowsGoal",
         "ExplicitRIP.Statement.NumericGoal"]
COUNTER_GOALS = ["ExplicitRIP.Statement.MachineGoal", "ExplicitRIP.Statement.RowsGoal"]
AXIOMS = {"Quot.sound", "propext", "Classical.choice"}
# Include the primitive targets used by this toolchain's Lake comparator.
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind Quot.sound propext Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
COMMIT = "0b77e12952ad39077d80d8bd6b66d601f225c321"
ENGINES = {
    "con-ron": ("con-ron",),
    "con-leche": ("con-leche",),
    "nanoda": ("nanoda_bin",),
    "paranoid": ("leanchecker-paranoid", "--from-export"),
    "lean": ("leanchecker", "--from-export"),
    "lean4lean": ("lean4lean", "--import"),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def tools_manifest(minimal=False):
    from verify import HERE, source_hash
    files = [Path(__file__), HERE / "verify.py", COMPARATOR]
    if not minimal:
        files.extend((DRIVER, PROPOSITION))
    return {p.name: source_hash(p) for p in files}


def reference_sources(machines=False):
    """The three TM2 challenges use a two-module, Mathlib-only closure."""
    from verify import IMPORT, sources, tree_hash
    units, deps, _ = sources([SPEC_IMPORTS[0]])
    require(set(units) == SPEC_MODULES and all(d.startswith("Mathlib.") for d in deps),
            "The standalone machine statement has additional dependencies")
    if not machines:
        text = PROPOSITION.read_text(encoding="utf-8")
        require(IMPORT.findall(text) == SPEC_IMPORTS, "Unexpected imports in the reference file")
        units, _, _ = sources(SPEC_IMPORTS)
        answers = {"RipSolution", "ProblemNine", "MinskySolution", "WordRowsSolution",
                   "BitSolution", "BitSimulation", "BitConsequence",
                   "NumericCompiler", "NumericDigits", "NumericSolution"}
        require(not answers.intersection(units), "Reference imports an answer module")
    return {"modules": len(units), "tree_sha256": tree_hash(units)}


def match_message(machines=False):
    prefix = "" if machines else "answer, machine_answer, machine_rows_answer, "
    return (f"MATCH {prefix}bit_answer, bit_rows_answer, numeric_answer, dependencies "
            f"and {len(PRIMITIVES)} primitives")


def verify_tree(build, catalog, *, reference=False):
    from verify import sources, digest as text_hash, source_hash, recorded_objects, HERE
    report = json.loads((build / "report.json").read_text(encoding="utf-8"))
    require(report["status"] == "PASS" and COMMIT in report["lean"], "Unexpected build report")
    require(source_hash(HERE / "verify.py") == report["verifier_sha256_lf"],
            "Unexpected build script version")
    obj_hashes = recorded_objects(build / "obj", [*report["modules_sha256_lf"], "AllProofs"])
    require(obj_hashes == report["objects_sha256"] and
            text_hash(json.dumps(obj_hashes, sort_keys=True).encode()) == report["object_tree_sha256"],
            "Compiled objects differ from the recorded build")
    require(source_hash(build / "src" / "AllProofs.lean") == report["combined_source_sha256_lf"],
            "Aggregate source differs from the build")
    current, _, checks = sources(SPEC_IMPORTS if reference else (None if catalog else MODULES))
    for name, text in current.items():
        expected = report["modules_sha256_lf"].get(name)
        require(text_hash(text.encode("utf-8")) == expected, f"Source mismatch in {name}")
        require((build / "src" / (name + ".lean")).read_text(encoding="utf-8") == text,
                f"Staged source mismatch in {name}")
        require((build / "obj" / (name + ".olean")).is_file(), f"Missing {name}.olean")
    if catalog or reference:
        hashes = {n: text_hash(t.encode("utf-8")) for n, t in current.items()}
        require(hashes == report["modules_sha256_lf"], "Missing modules in the complete rebuild")
        require(text_hash(json.dumps(hashes, sort_keys=True).encode()) == report["source_tree_sha256"],
                "The source tree fingerprint disagrees with its file digests")
        require(checks == sorted(report["combined_axioms"]), "Rebuild target mismatch")
        if reference:
            require(not catalog and set(report["selected_roots"] or []) == set(SPEC_IMPORTS),
                    "Only a separate reference build is allowed")
        else:
            require(report["kernel_replay"] and report["selected_roots"] is None,
                    "Catalog export requires a full rebuild with --kernel")
            require(catalog == checks, "Catalog mismatch")
        require((build / "obj" / "AllProofs.olean").is_file(), "Missing AllProofs.olean")
    return report


def spec_export(lean, exporter, paths, env, out, machines=False):
    from verify import no_collisions, source_hash
    expected = out / "expected"
    expected.mkdir()
    closure = reference_sources(machines)
    module, roots = SPEC_IMPORTS[0], GOALS
    if not machines:
        module, roots = "Expected", ["RipCheck.expected", *COUNTER_GOALS, *GOALS]
        no_collisions(paths, ["Expected"])
        code = PROPOSITION.read_text(encoding="utf-8")
        staged = expected / "Expected.lean"
        staged.write_text(code, encoding="utf-8", newline="\n")
        subprocess.run([lean, "-DwarningAsError=true", "-o", "Expected.olean", "Expected.lean"],
                       cwd=expected, env=env, check=True)
        require(source_hash(staged) == source_hash(PROPOSITION), "Reference source changed")
    filename = expected / "expected.ndjson"
    with filename.open("xb") as f:
        subprocess.run([exporter, module, "--", *roots, *PRIMITIVES],
                       cwd=expected, env={**env, "LEAN_PATH": str(expected) + os.pathsep + env["LEAN_PATH"]},
                       check=True, stdout=f)
    require(closure == reference_sources(machines), "Reference imports changed")
    return filename


def compare_type(lean, expected, solution, env, out, machines=False):
    from verify import child, source_hash
    mode = "machines" if machines else "all"
    print(f"Comparing the independently compiled propositions ({mode})", flush=True)
    before = digest(expected)
    comparator_hash = source_hash(COMPARATOR)
    message = child([lean, "-DwarningAsError=true", "--run", COMPARATOR, mode, expected,
                     solution, *PRIMITIVES], out, env, out / "comparison.log")
    require(message == match_message(machines), f"Unexpected type comparison log: {message}")
    require(before == digest(expected), "The reference proposition changed while comparing")
    require(comparator_hash == source_hash(COMPARATOR), "The comparator changed")
    return {"status": "PASS", "expected_sha256": before, "scope": mode,
            "comparator_sha256_lf": comparator_hash, "message": message}


def export(build, pfr, path, env, catalog, out):
    from verify import upstream, no_collisions, source_hash, direct_objects
    report = verify_tree(build, catalog)
    require(not path.exists(), f"Choose a new output path for {path}")
    path.parent.mkdir(exist_ok=True, parents=True)
    for k in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(k, None)
    lean, _, paths, version, pins = upstream(pfr, env, report["upstream_imports"],
                                             argparse.Namespace(prepare=False))
    require(version == report["lean"] and pins == report["dependencies"] and
            digest(Path(lean)) == report["compiler_sha256"], "Upstream toolchain differs from the build")
    no_collisions(paths, [*report["modules_sha256_lf"], "AllProofs"])
    require(direct_objects(paths, report["upstream_imports"]) == report["direct_imports_sha256"],
            "Direct imports differ from the rebuild")
    upstream_paths = paths
    paths = [build / "obj", *paths]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    exporter = Path(lean).with_name("leanexport" + Path(lean).suffix)
    require(exporter.is_file(), "leanexport not found beside Lean")
    expected = None
    if catalog:
        expected = spec_export(lean, exporter, paths, env, out)
        names = out / "targets.txt"
        names.write_text("\n".join([*catalog, *PRIMITIVES]) + "\n", encoding="utf-8", newline="\n")
        command = [lean, "-DwarningAsError=true", "--run", str(DRIVER), str(names)]
    else:
        command = [exporter, *MODULES, "--", *ROOTS, *PRIMITIVES]
    with path.open("xb") as f:
        subprocess.run(command, cwd=pfr, env=env, stdout=f, check=True)
    require(report == verify_tree(build, catalog), "Build changed during export")
    require(direct_objects(upstream_paths, report["upstream_imports"]) == report["direct_imports_sha256"],
            "Direct imports changed during export")
    binding = {"source_tree_sha256": report["source_tree_sha256"],
               "object_tree_sha256": report["object_tree_sha256"],
               "rebuild_report_sha256": digest(build / "report.json")}
    if catalog:
        binding["expected_source_sha256_lf"] = source_hash(PROPOSITION)
        binding["reference_sources"] = reference_sources()
        binding["machine_sources"] = reference_sources(machines=True)
        binding["export_driver_sha256_lf"] = source_hash(DRIVER)
        binding["leanexport_sha256"] = digest(exporter)
    return binding, expected, lean


def distinct_keys(pairs):
    item = dict(pairs)
    if len(item) != len(pairs):
        raise ValueError("Duplicate JSON key in the proof stream")
    return item


def inspect(path, catalog, *, minimal=False):
    # Read every JSON record. Whitespace and field order cannot conceal
    # a declaration. The proof checkers below interpret the expressions.
    decoder = json.JSONDecoder(object_pairs_hook=distinct_keys)
    expressions = {"bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj",
                   "natVal", "strVal", "mdata"}
    levels = {"succ", "max", "imax", "param"}
    declared = set()
    names = {0: ()}
    require(not (catalog and minimal), "A minimal replay cannot require a source catalog")
    required = MACHINE_THEOREMS if minimal else ROOTS + (EXTRA_THEOREMS if catalog else [])
    roots = {tuple(r.split(".")) for r in required}
    pending = {tuple(n.split(".")) for n in catalog}
    allowed = {tuple(r.split(".")) for r in AXIOMS}
    found, axioms = set(), set()
    counts = collections.Counter()
    coverage = collections.Counter()
    h_lf = hashlib.sha256()

    def declaration(d):
        name = names[d["name"]]
        require(name and name not in declared, f"Duplicate or anonymous declaration {name}")
        require(d.get("safety", "safe") == "safe" and d.get("isUnsafe", False) is False,
                f"Unexpected safety flag for {name}")
        declared.add(name)
        return name

    with path.open("rb") as f:
        first = f.readline()
        header = decoder.decode(first.decode("utf-8"))
        require(set(header) == {"meta"}, "Unexpected export header")
        meta = header["meta"]
        h_lf.update(first.replace(b"\r\n", b"\n"))
        require(meta["lean"]["githash"] == COMMIT, "Export has the wrong toolchain")
        require(meta["format"]["version"] == "3.1.0", "Unexpected export format")
        for line in f:
            h_lf.update(line.replace(b"\r\n", b"\n"))
            row = decoder.decode(line.decode("utf-8"))
            if "ie" in row:
                require(len(row) == 2 and bool(expressions.intersection(row)),
                        "Malformed expression record")
                continue
            if "il" in row:
                require(len(row) == 2 and bool(levels.intersection(row)), "Malformed level record")
                continue
            if "in" in row:
                require(len(row) == 2 and ("str" in row or "num" in row), "Malformed name record")
                key = row["in"]
                require(key not in names, "Duplicate name ID")
                tag = row["str"] if "str" in row else row["num"]
                part = tag["str"] if "str" in row else tag["i"]
                names[key] = names[tag["pre"]] + (part,)
                continue
            require(len(row) == 1, "Unexpected record with multiple declaration tags")
            kind = next(iter(row))
            counts[kind] += 1
            if kind == "inductive":
                for group in ("types", "ctors", "recs"):
                    for d in row[kind][group]:
                        name = declaration(d)
                        if name in pending:
                            pending.remove(name)
                            coverage[{"types": "inductive", "ctors": "ctor", "recs": "rec"}[group]] += 1
            elif kind == "quot":
                declaration(row[kind])
            elif kind in {"thm", "axiom", "def", "opaque"}:
                d = row[kind]
                name = declaration(d)
                if kind == "axiom":
                    require(d["isUnsafe"] is False and name in allowed, f"Unexpected axiom {name}")
                    axioms.add(name)
                else:
                    require("value" in d, f"Missing proof or definition value for {name}")
                    if name in roots:
                        require(kind == "thm" and name not in found, "Invalid theorem record")
                        found.add(name)
                    if name in pending:
                        pending.remove(name)
                        coverage[kind] += 1
            else:
                raise RuntimeError(f"Unknown declaration record {kind}")
    require(roots == found, f"Missing theorems {roots - found}")
    require(axioms == allowed and counts["axiom"] == len(allowed),
            f"Expected exactly the standard axioms, got {axioms}")
    require(not pending, f"Missing catalog declarations: {sorted(pending)[:15]}")
    return {"metadata": meta, "sha256_lf": h_lf.hexdigest(), "roots": required,
            "catalog_coverage": dict(coverage),
            "catalog_sha256_lf": hashlib.sha256(
                ("\n".join(catalog)+"\n").encode()).hexdigest() if catalog else None,
            "declaration_records": dict(counts), "distinct_constant_names": len(declared),
            "axioms": sorted(AXIOMS)}


def accepts(key, counts, log):
    total = sum(counts.values())
    if key in {"con-ron", "con-leche"}:
        return f"{key}: accepted {total} declarations (--verified)" in log.splitlines()
    if key in {"lean", "paranoid"}:
        return log.strip() == "Lean default kernel accepts the solution"
    if key == "lean4lean":
        return f"checked {total-counts['axiom']} declarations" in log.splitlines()
    # With this release nanoda has no mandatory success message.
    return key == "nanoda"


def check_engine(key, args, env, counts):
    engine, *flags = ENGINES[key]
    exe = shutil.which(engine, path=str(args.bin) if args.bin else env["PATH"])
    if not exe:
        return {"status": "UNAVAILABLE", "executable": engine}
    if args.bin:
        require(Path(exe).absolute().parent == args.bin, f"Unexpected path for {engine}")
    binary_hash = digest(Path(exe))
    item = args.file
    if key == "nanoda":
        item = args.out / "nanoda.json"
        item.write_text(json.dumps({
            "export_file_path": str(args.file),
            "permitted_axioms": sorted(AXIOMS),
            "unpermitted_axiom_hard_error": True,
            "num_threads": args.threads,
            "nat_extension": True,
            "string_extension": True,
        }), encoding="utf-8")
    start = time.monotonic()
    with (args.out / (key + ".log")).open("wb") as f:
        proc = subprocess.run([exe, *flags, str(item)], cwd=args.out, env=env,
                              stdout=f, stderr=subprocess.STDOUT)
    log = (args.out / (key + ".log")).read_text(encoding="utf-8", errors="replace")
    require(binary_hash == digest(Path(exe)), f"Checker {engine} changed during replay")
    ok = proc.returncode == 0 and accepts(key, counts, log)
    return {"status": "PASS" if ok else "FAIL",
            "exit_code": proc.returncode, "executable": engine, "binary_sha256": binary_hash,
            "elapsed_seconds": round(time.monotonic() - start, 2), "message": log.strip()[-1500:]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, required=True, help="Proof export in NDJSON format")
    parser.add_argument("--out", type=Path, required=True, help="New directory for logs and report")
    parser.add_argument("--build", type=Path, help="Generate the file from this verify.py output")
    parser.add_argument("--catalog", action="store_true",
                        help="Include and look for every #print axioms target of the local sources")
    parser.add_argument("--pfr", type=Path, help="Pinned PFR checkout, required with --build")
    parser.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    parser.add_argument("--expected", type=Path,
                        help="Separate proposition export for comparison in standalone mode")
    parser.add_argument("--machines-only", action="store_true",
                        help="Compare just the three binary TM2 goals using the two-module specification")
    parser.add_argument("--expected-sha256", help="Required hash of the reference if specified")
    parser.add_argument("--sha256", help="Check raw file hash before replay")
    parser.add_argument("--sha256-lf", help="Check LF-normalized hash before replay")
    parser.add_argument("--engines", nargs="+", choices=ENGINES, default=list(ENGINES))
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    minimal = args.machines_only and not args.catalog
    stamps = tools_manifest(minimal)
    env = os.environ.copy()
    for k in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(k, None)
    env.update(LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS=str(args.threads),
               RAYON_NUM_THREADS=str(args.threads))
    if args.bin:
        args.bin = args.bin.resolve()
        env["PATH"] = str(args.bin) + os.pathsep + env.get("PATH", "")
    args.file, args.out = args.file.resolve(), args.out.resolve()
    require(args.threads > 0, "Must have at least one worker")
    args.out.mkdir(exist_ok=False, parents=True)
    catalog = []
    if args.catalog:
        from verify import sources
        _, _, catalog = sources(None)
        require(set(ROOTS + EXTRA_THEOREMS) <= set(catalog), "Missing key theorem in source catalog")
    binding = {"source_tree_sha256": None}
    expected = args.expected.resolve() if args.expected else None
    require(not expected or ((args.catalog or minimal) and not args.build),
            "Use --expected with --catalog or --machines-only in standalone mode")
    require(not args.machines_only or expected, "Use --machines-only with --expected")
    require(not args.expected_sha256 or expected, "Use --expected-sha256 with --expected")
    require(len(args.engines) == len(set(args.engines)), "Duplicate replay engine")
    lean = shutil.which("lean", path=str(args.bin) if args.bin else env["PATH"])
    require(lean, "The pinned Lean release is required for a standalone replay")
    if args.bin:
        require(Path(lean).absolute().parent == args.bin, "Lean executable outside the requested --bin")
    from verify import child
    version = child([lean, "--version"], args.out, env)
    require(COMMIT in version, "Unexpected Lean release")
    if args.build:
        require(args.pfr, "Specify the PFR checkout with --pfr")
        print("Exporting theorems and their transitive dependencies", flush=True)
        binding, expected, lean = export(args.build.resolve(), args.pfr.resolve(), args.file,
                                         env.copy(), catalog, args.out)
        if args.bin:
            require(Path(lean).absolute().parent == args.bin, "Lake selected a different --bin directory")
    if args.expected_sha256:
        require(digest(expected) == args.expected_sha256.lower(), "Unexpected reference SHA-256")
    raw = digest(args.file)
    require(not args.sha256 or args.sha256.lower() == raw, "Unexpected SHA-256")
    report = inspect(args.file, catalog, minimal=minimal)
    require(not args.sha256_lf or args.sha256_lf.lower() == report["sha256_lf"],
            "Unexpected LF-normalized SHA-256")
    report.update(status="PENDING", sha256=raw, file_bytes=args.file.stat().st_size, lean=version,
                  script_sha256_lf=stamps["check_export.py"],
                  comparison_scope=("machines" if args.machines_only else "all") if expected else "none",
                  engines={}, **binding)
    print(f"Found {len(report['roots'])} key theorems and {sum(report['declaration_records'].values())}"
          f" declaration records. SHA-256 {raw}", flush=True)
    manifest = args.out / "report.json"

    def save():
        manifest.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                            encoding="utf-8", newline="\n")

    save()
    if expected:
        report["comparison"] = compare_type(lean, expected, args.file, env.copy(), args.out,
                                            args.machines_only)
        save()
    else:
        print("Proof replay only. No separately compiled proposition was supplied.", flush=True)
    for key in args.engines:
        print(f"Checking with {key}", flush=True)
        item = check_engine(key, args, env, report["declaration_records"])
        report["engines"][key] = item
        save()
        print(key, item["status"], item.get("elapsed_seconds"), flush=True)
    require(raw == digest(args.file), "Proof export changed during checking")
    require(stamps == tools_manifest(minimal), "A verification tool changed during replay")
    ok = all(item["status"] == "PASS" for item in report["engines"].values())
    report["status"] = "PASS" if ok else "FAIL"
    save()
    print(report["status"], manifest, flush=True)
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
