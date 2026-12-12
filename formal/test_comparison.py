"""Exercise the Lean comparator against individually altered specifications.

Use the same Mathlib environment as reference.py. Supply the genuine
machine-only reference and proof exports. Each negative test elaborates
a fresh specification in a temporary directory. The proof never changes.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from threading import Semaphore
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_export import (COMMIT, COMPARATOR, PRIMITIVES, SPEC_MODULES, compare_type,
                          digest, reference_sources, tools_manifest)
from verify import HERE, child, require, source_hash


CASES = {
    "support": ("RipStatement", "I.card ≤ k", "I.card ≤ k + 1"),
    "sign": ("RipStatement", "else -((√(m:ℝ):ℂ))⁻¹", "else ((√(m:ℝ):ℂ))⁻¹"),
    "exponent": ("RipStatement", "2/3 + 1/100000", "2/3 + 0/100000"),
    "packet": ("BitStatement", "P.io (packet x r c)", "P.io (packet x c r)"),
    "time": ("BitStatement", "((x+2)^a)", "((x+2)^(x+a))"),
    "space": ("BitStatement", "(a * (x+2).size)", "(a * (x+2))"),
    "rows": ("BitStatement", "N m ≤ (m+1)^2", "N m ≤ (m+1)^3"),
    "digit": ("BitStatement", "then (2:ℂ)^k.val else", "then (2:ℂ)^(k.val+1) else"),
    "address": ("BitStatement", "P.Executes n (4*(n+1)+p+1)", "P.Executes n (4*(n+1)+p+2)"),
    "error": ("BitStatement", "i j‖ < ((2:ℝ)^p)⁻¹", "i j‖ ≤ ((2:ℝ)^p)⁻¹"),
}


def changed(code, case):
    _, old, new = CASES[case]
    require(code.count(old) == 1, f"Expected a single edit for {case}")
    return code.replace(old, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, required=True, help="Proof NDJSON")
    parser.add_argument("--expected", type=Path, required=True, help="Machine reference NDJSON")
    parser.add_argument("--out", type=Path, required=True, help="New output directory")
    parser.add_argument("--jobs", type=int, default=1, help="Maximum simultaneous comparisons")
    parser.add_argument("--positive", type=Path, help="Completed --machines-only replay report for these exact inputs")
    args = parser.parse_args()
    require(args.jobs >= 1, "Expected at least one worker")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    proof, expected = args.file.resolve(), args.expected.resolve()
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    require(env.get("LEAN_PATH"), "Run under 'lake env' with Mathlib available")
    env["LEAN_PATH"] = os.pathsep.join(str(Path(s).resolve()) for s in env["LEAN_PATH"].split(os.pathsep) if s)
    prefix = Path(child(["lean", "--print-prefix"], Path.cwd(), env))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    clean = {k: v for k, v in env.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")}
    version = child([lean, "--version"], out, clean)
    require(COMMIT in version, "Unexpected Lean release")
    script = Path(__file__).resolve()
    stamps = tools_manifest(True)
    report = {"lean": version, "script_sha256_lf": source_hash(script), "sha256": digest(proof),
              "sources": reference_sources(True), "tools_sha256_lf": stamps,
              "jobs": args.jobs, "rejected": {}}
    if args.positive:
        previous = json.loads(args.positive.read_text(encoding="utf-8"))
        positive = previous["comparison"]
        require(previous["status"] == positive["status"] == "PASS" and previous["lean"] == version and
                previous["sha256"] == report["sha256"] and positive["scope"] == "machines" and
                previous["script_sha256_lf"] == stamps["check_export.py"] and
                positive["comparator_sha256_lf"] == source_hash(COMPARATOR) and
                positive["expected_sha256"] == digest(expected), "Mismatched standalone comparison")
        report["positive"] = positive
        report["positive_report_sha256"] = digest(args.positive)
    else:
        report["positive"] = compare_type(lean, expected, proof, clean, out, True)
    exports = Semaphore(2)

    def control(case):
        module, old, new = CASES[case]
        print(f"Testing {case} in {module}", flush=True)
        with TemporaryDirectory(dir=out) as directory:
            work = Path(directory)
            for name in [*(n + ".lean" for n in SPEC_MODULES),
                         "verify.py", "reference.py", "check_export.py", "tools/CompareStatement.lean"]:
                code = (HERE / name).read_text(encoding="utf-8")
                dest = work / name
                dest.parent.mkdir(exist_ok=True)
                if name == module + ".lean":
                    code = changed(code, case)
                dest.write_text(code, encoding="utf-8", newline="\n")
            with exports:
                subprocess.run([sys.executable, "-B", "reference.py", "--out", "goal"],
                               env=env, cwd=work, check=True)
            forged = work / "goal/expected/expected.ndjson"
            require(digest(forged) != report["positive"]["expected_sha256"],
                    "The modified specification did not change the export")
            result = subprocess.run([lean, "-DwarningAsError=true", "--run", COMPARATOR,
                                     "machines", forged, proof, *PRIMITIVES],
                                    env=clean, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = result.stdout.decode("utf-8", errors="replace").strip()
            require(result.returncode != 0 and "Const does not match between challenge and target" in log,
                    f"The comparator did not reject {case} for a declaration mismatch: {log}")
            print(f"Rejected {case} with code {result.returncode}: {log}", flush=True)
            return case, {"module": module, "original": old, "changed": new,
                          "goal_sha256": digest(forged), "exit_code": result.returncode,
                          "message": log}

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        report["rejected"] = dict(pool.map(control, CASES))
    require(report["sha256"] == digest(proof) and report["positive"]["expected_sha256"] == digest(expected)
            and report["sources"] == reference_sources(True) and stamps == tools_manifest(True)
            and report["script_sha256_lf"] == source_hash(script), "Comparison inputs changed")
    report["status"] = "PASS"
    (out / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                                     encoding="utf-8", newline="\n")
    print(f"PASS for the original and {len(CASES)} negative controls", flush=True)


if __name__ == "__main__":
    main()
