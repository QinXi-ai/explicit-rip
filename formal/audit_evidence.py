"""Match the distributed verification receipts to this copy of the sources.

This offline consistency check uses Python 3.10+ and the standard library.
It does not run a proof checker. See README.md for the actual replay.
"""
from __future__ import annotations

import argparse
import gzip
import json
from pathlib import Path
import re

from check_export import (COMPARATOR, DRIVER, ENGINES, EXTRA_THEOREMS, MACHINE_THEOREMS,
                          PROPOSITION, ROOTS, SPEC_IMPORTS, accepts, digest as file_digest,
                          match_message, reference_sources, tools_manifest)
from verify import (ALLOWED, HERE, LEAN_REV, MATHLIB_REV, PFR_REV, audit,
                    digest, example_files, require, sources)

DATA = HERE / "evidence"
ROOT = HERE.parent


def read(filename):
    return json.loads((DATA / filename).read_text(encoding="utf-8"))


def text_hash(path):
    return digest(path.read_text(encoding="utf-8").encode())


def check_sources(report):
    units, external, catalog = sources(None)
    hashes = {n: digest(t.encode()) for n, t in units.items()}
    tree = digest(json.dumps(hashes, sort_keys=True).encode())
    require(report["status"] == "PASS" and report["selected_roots"] is None,
            "Expected a full successful build")
    require(LEAN_REV in report["lean"] and report["pfr"] == PFR_REV and
            report["dependencies"]["mathlib"] == MATHLIB_REV, "Unexpected versions")
    require(report["upstream_imports"] == external, "Unexpected upstream imports")
    require({n + ".olean" for n in external} <= set(report["direct_imports_sha256"]),
            "A direct import is missing from the build manifest")
    require(report["module_count"] == len(units) and report["modules_sha256_lf"] == hashes
            and report["source_tree_sha256"] == tree, "Proof sources differ from the report")
    objects = report["objects_sha256"]
    require(set(objects) == {name + ".olean" for name in [*units, "AllProofs"]}
            and digest(json.dumps(objects, sort_keys=True).encode()) == report["object_tree_sha256"],
            "Object manifest mismatch")
    require(report["verifier_sha256_lf"] == text_hash(HERE / "verify.py"),
            "The build script differs from the recorded version")
    combined = "\n".join([*(f"import {n}" for n in units), "",
                          *(f"#print axioms {c}" for c in catalog), ""])
    # A valid topological ordering may depend on the Python version. The
    # distributed aggregate records the exact order chosen in this build.
    saved = (DATA / "AllProofs.lean").read_text(encoding="utf-8")
    require(digest(saved.encode()) == report["combined_source_sha256_lf"], "Aggregate mismatch")
    require(sorted(combined.splitlines()) == sorted(saved.splitlines()), "Different aggregate targets")
    axioms = (DATA / "axioms.log").read_text(encoding="utf-8")
    found = audit(axioms, catalog, "AllProofs")
    require(found == report["combined_axioms"] and len(found) == len(catalog) ==
            report["axiom_queries"], "Inconsistent axiom queries")
    require(report["kernel_replay"] and
            (DATA / "kernel.log").read_text().strip() == "replaying AllProofs with --fresh",
            "Missing fresh kernel replay")
    cases = {}
    for path in example_files():
        code = path.read_text(encoding="utf-8")
        cases[path.relative_to(HERE).as_posix()] = {
            "sha256_lf": digest(code.encode()),
            "guard_count": len(re.findall(r"^#guard\s", code, re.M)),
        }
    require(cases == report["examples"], "Mismatched executable examples")
    print(f"Sources {tree}\n{len(units)} modules, {len(found)} axiom queries, "
          f"{sum(item['guard_count'] for item in cases.values())} executable guards")
    return tree, report["object_tree_sha256"], catalog


def comparison(report, log, machines=False):
    item = report["comparison"]
    scope = "machines" if machines else "all"
    require(report["comparison_scope"] == item["scope"] == scope and
            item["status"] == "PASS" and item["comparator_sha256_lf"] == text_hash(COMPARATOR)
            and item["message"] == (DATA / log).read_text(encoding="utf-8").strip()
            == match_message(machines), f"Invalid {scope} comparison in {log}")
    return item["expected_sha256"]


def check_export(report, tree, objects, catalog):
    require(report["status"] == "PASS" and report["source_tree_sha256"] == tree,
            "Export report is missing or for another build")
    require(report["object_tree_sha256"] == objects and
            report["rebuild_report_sha256"] == file_digest(DATA / "rebuild.json"),
            "Export was taken from a different object manifest")
    require(report["script_sha256_lf"] == text_hash(HERE / "check_export.py") and
            report["export_driver_sha256_lf"] == text_hash(DRIVER) and
            report["expected_source_sha256_lf"] == text_hash(PROPOSITION),
            "Changed exporter or expected proposition")
    require(report["reference_sources"] == reference_sources() and
            report["machine_sources"] == reference_sources(True),
            "Reference import closures differ from those in the export")
    comparison(report, "comparison.log")
    require(report["metadata"]["lean"]["githash"] == LEAN_REV and
            set(report["axioms"]) == ALLOWED and report["declaration_records"]["axiom"] == len(ALLOWED),
            "Unexpected toolchain or axiom list")
    require(report["roots"] == [*ROOTS, *EXTRA_THEOREMS], "Different key theorems")
    require(sum(report["catalog_coverage"].values()) == len(catalog) and
            report["catalog_sha256_lf"] == digest(("\n".join(catalog)+"\n").encode()),
            "Catalog mismatch")
    require(set(report["engines"]) == {"con-ron"}, "Missing build-bound proof replay")
    anchor = report["engines"]["con-ron"]
    anchor_log = (DATA / "catalog-con-ron.log").read_text(encoding="utf-8")
    require(anchor["status"] == "PASS" and anchor["exit_code"] == 0
            and anchor["message"] == anchor_log.strip()[-1500:]
            and accepts("con-ron", report["declaration_records"], anchor_log),
            "Missing successful proof replay from the source export")
    replay = read("engines.json")
    require(replay["status"] == "PASS" and replay["comparison_scope"] == "none"
            and replay["source_tree_sha256"] is None, "Expected a separate proof-only replay")
    for key in ("sha256", "sha256_lf", "file_bytes", "metadata", "script_sha256_lf",
                "declaration_records", "distinct_constant_names", "axioms", "lean",
                "catalog_sha256_lf", "catalog_coverage", "roots"):
        require(replay[key] == report[key], f"Independent replay mismatch for {key}")
    require(set(replay["engines"]) == set(ENGINES), "Missing replay program")
    for name, item in replay["engines"].items():
        require(item["status"] == "PASS" and item["exit_code"] == 0, f"Replay failed for {name}")
        log = (DATA / "replay" / f"{name}.log").read_text(encoding="utf-8", errors="replace")
        require(item["message"] == log.strip()[-1500:] and
                accepts(name, report["declaration_records"], log), f"Log mismatch for {name}")
    print(f"Export {report['sha256']}\n{sum(report['declaration_records'].values())} "
          f"declaration records, {len(replay['engines'])} replay results")


def check_goal(filename, machines):
    goal = read(filename)
    driver = "refresh_reference.py" if "incremental" in goal else "reference.py"
    require(goal["status"] == "PASS" and LEAN_REV in goal["lean"] and
            goal["scope"] == ("machines" if machines else "all") and
            goal["sources"] == reference_sources(machines) and goal["bytes"] > 0 and
            goal["script_sha256_lf"] == text_hash(HERE / driver) and
            goal["tools_sha256_lf"] == tools_manifest(machines), f"Reference mismatch in {filename}")
    require(("windows" if filename.startswith("windows") else "linux") in goal["lean"],
            f"Wrong platform for {filename}")
    return goal


def check_replay(report, prefix, goal, machines):
    replay = read(f"{prefix}-replay.json")
    for key in ("sha256", "sha256_lf", "file_bytes", "metadata", "script_sha256_lf",
                "declaration_records", "distinct_constant_names", "axioms"):
        require(replay[key] == report[key], f"{prefix} proof mismatch for {key}")
    require(replay["source_tree_sha256"] is None and replay["lean"] == goal["lean"],
            f"Expected a standalone replay on the platform of the {prefix} export")
    if machines:
        require(replay["roots"] == MACHINE_THEOREMS and replay["catalog_sha256_lf"] is None
                and replay["catalog_coverage"] == {}, "Expected a replay without the full sources")
    else:
        for key in ("catalog_sha256_lf", "catalog_coverage", "roots"):
            require(replay[key] == report[key], f"Windows catalog mismatch for {key}")
    require(comparison(replay, f"{prefix}-comparison.log", machines) == goal["sha256"],
            f"{prefix} goal mismatch")
    require(set(replay["engines"]) == {"con-ron"}, f"Unexpected {prefix} replay engines")
    run = replay["engines"]["con-ron"]
    log = (DATA / f"{prefix}-con-ron.log").read_text(encoding="utf-8")
    require(run["status"] == replay["status"] == "PASS" and run["exit_code"] == 0 and
            accepts("con-ron", report["declaration_records"], log) and
            run["message"] == log.strip()[-1500:], f"Missing {prefix} proof replay")


def check_headers(filename, provenance, units):
    from check_imports import EXTRA, expected_graph
    result = read(filename)
    hashes = {n: digest(t.encode()) for n, t in units.items()}
    require(result["status"] == "PASS" and result["modules"] == len(units)
            and result["lean"] == provenance["lean"]
            and result["compiler_sha256"] == provenance["compiler_sha256"]
            and result["extra_import_detected"] == EXTRA
            and result["script_sha256_lf"] == text_hash(HERE / "check_imports.py")
            and result["direct_imports"] == expected_graph(units)
            and result["tree_sha256"] == digest(json.dumps(hashes, sort_keys=True).encode()),
            f"Lean import check mismatch in {filename}")


def check_references(report):
    goal = check_goal("windows-goal.json", False)
    build = read("windows-build.json")
    units, deps, targets = sources(SPEC_IMPORTS)
    hashes = {n: digest(t.encode()) for n, t in units.items()}
    base = build["modules_sha256_lf"]
    require(set(base) == set(hashes) and
            digest(json.dumps(base, sort_keys=True).encode()) == build["source_tree_sha256"],
            "Invalid Windows build manifest")
    if "incremental" in goal:
        delta = goal["incremental"]
        objects = delta["objects_sha256"]
        require(delta["recompiled"] == ["BitStatement"] and delta["reused"] == len(units)-1
                and {n for n in base if hashes[n] != base[n]} <= {"BitStatement"}
                and set(objects) == {n + ".olean" for n in units}
                and all(h == build["objects_sha256"][n] for n, h in objects.items()
                        if n != "BitStatement.olean"), "Incremental import mismatch")
    else:
        require(hashes == base, "Windows build differs from current sources")
    require(build["status"] == "PASS" and build["lean"] == goal["lean"] and
            build["compiler_sha256"] == goal["compiler_sha256"] and
            build["pfr"] == PFR_REV and build["dependencies"]["mathlib"] == MATHLIB_REV and
            set(build["selected_roots"]) == set(SPEC_IMPORTS) and build["upstream_imports"] == deps
            and build["module_count"] == len(units) and
            digest(json.dumps(hashes, sort_keys=True).encode()) == goal["sources"]["tree_sha256"] and
            build["verifier_sha256_lf"] == text_hash(HERE / "verify.py") and
            sorted(build["combined_axioms"]) == targets and
            all(set(v) <= ALLOWED for v in build["combined_axioms"].values()) and
            goal["build_sha256"] == file_digest(DATA / "windows-build.json") and
            goal["expected_source_sha256_lf"] == text_hash(PROPOSITION) and
            goal["sha256"] == report["comparison"]["expected_sha256"],
            "Full Windows reference differs from the Linux reference or local sources")
    win = check_goal("windows-machines.json", True)
    linux = check_goal("linux-machines.json", True)
    require((win["bytes"], win["sha256"]) == (linux["bytes"], linux["sha256"]) and
            win["sha256"] != goal["sha256"], "Machine-only reference mismatch")
    check_replay(report, "windows", goal, False)
    check_replay(report, "machines", linux, True)
    check_replay(report, "windows-spec", win, True)
    spec = sources(["BitStatement"])[0]
    check_headers("windows-imports.json", win, spec)
    check_headers("linux-imports.json", linux, spec)
    check_headers("build-imports.json", read("rebuild.json"), sources(None)[0])
    print("Direct Lean import headers match on both platforms and for the full source tree")
    check_negatives(report, linux)
    print("Both cross-platform reference pairs and standalone con-ron receipts match")


def check_negatives(report, linux):
    from test_comparison import CASES, changed
    tests = read("negative.json")
    if "positive_report_sha256" in tests:
        require(tests["positive_report_sha256"] == file_digest(DATA / "machines-replay.json"),
                "Positive comparison report mismatch")
    require(tests["status"] == "PASS" and tests["lean"] == linux["lean"] and
            tests["sha256"] == report["sha256"] and tests["sources"] == linux["sources"] and
            tests["script_sha256_lf"] == text_hash(HERE / "test_comparison.py") and
            tests["tools_sha256_lf"] == tools_manifest(True) and
            tests["positive"] == read("machines-replay.json")["comparison"] and
            set(tests["rejected"]) == set(CASES), "Incorrect comparison controls")
    hashes = {linux["sha256"]}
    for name, (module, old, new) in CASES.items():
        changed((HERE / (module + ".lean")).read_text(encoding="utf-8"), name)
        item = tests["rejected"][name]
        require((item["module"], item["original"], item["changed"]) == (module, old, new)
                and item["exit_code"] != 0 and item["goal_sha256"] not in hashes and
                "Const does not match between challenge and target" in item["message"],
                f"Invalid rejection evidence for {name}")
        hashes.add(item["goal_sha256"])
    print(f"Original specification accepted, {len(CASES)} changed specifications rejected")


def check_finite():
    report = read("finite.json")
    tests = report["tests"]
    expected = {path.name for path in (ROOT / "checks").glob("check_v3_*_audit.py")}
    expected.update({"check_explicit_rip_parameters.py", "check_sharp_line_support.py",
                     "check_tensor_end_to_end.py", "check_tensor_frame.py", "check_slope_sampler.py"})
    require(report["status"] == "PASS" and set(tests) == expected and
            all(t["status"] == "PASS" and t["exit_code"] == 0 for t in tests.values()),
            "Incomplete finite checks")
    files = {"checks/" + name for name in expected | {"check_rip.py"}}
    files.update(p.relative_to(ROOT).as_posix() for p in (ROOT / "proof").glob("*.tex")
                 if p.name != "explicit_rip_zh.tex")
    require({n: text_hash(ROOT / n) for n in files} == report["files_sha256_lf"],
            "Manuscript or finite checks differ from tested files")
    print(f"{len(tests)} finite checks covering {len(files)} source files")


def check_file(path, export, output, key="proof"):
    import hashlib
    require(file_digest(path) == read("files.json")[key + "_gzip_sha256"],
            f"Compressed {key} hash mismatch")
    raw = hashlib.sha256()
    size = 0
    with gzip.open(path, "rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            raw.update(block)
            size += len(block)
    require(size == export["file_bytes"] and raw.hexdigest() == export["sha256"],
            f"Uncompressed {key} differs from the checked file")
    print(f"{key} compressed and uncompressed hashes match, {size} uncompressed bytes")
    if output is not None:
        import shutil
        output.parent.mkdir(exist_ok=True, parents=True)
        with gzip.open(path, "rb") as src, output.open("xb") as target:
            shutil.copyfileobj(src, target)
        require(file_digest(output) == export["sha256"], "Extracted file hash mismatch")
        print(f"Wrote {output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path, help="Optional distributed NDJSON gzip file")
    parser.add_argument("--extract", type=Path, help="Write the verified stream at a new path")
    parser.add_argument("--goal", type=Path, help="Optional reference proposition gzip file")
    parser.add_argument("--extract-goal", type=Path, help="Write the verified reference at a new path")
    args = parser.parse_args()
    require(args.proof or not args.extract, "Use --proof with --extract")
    require(args.goal or not args.extract_goal, "Use --goal with --extract-goal")
    tree, objects, catalog = check_sources(read("rebuild.json"))
    export = read("catalog.json")
    check_export(export, tree, objects, catalog)
    check_references(export)
    check_finite()
    files = read("files.json")
    for name, h in files["extra_sources_sha256_lf"].items():
        require(text_hash(ROOT / name) == h, f"Changed source {name}")
    require(file_digest(ROOT / "docs/pdf/explicit_rip.pdf") == files["pdf_sha256"], "PDF mismatch")
    require(file_digest(ROOT / "docs/pdf/explicit_rip_zh.pdf") == files["overview_sha256"],
            "Chinese overview mismatch")
    if args.proof:
        check_file(args.proof, export, args.extract)
    if args.goal:
        goal = read("windows-goal.json")
        check_file(args.goal, {"file_bytes": goal["bytes"], "sha256": goal["sha256"]},
                   args.extract_goal, "goal")
    print("PASS for consistency of the saved evidence. No proof checker was run.")


if __name__ == "__main__":
    main()
