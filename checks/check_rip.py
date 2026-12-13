"""Run the finite cross-checks for the three-factor RIP construction.

Use Python 3.10+ with NumPy. No network access, Lean installation, or
manuscript build is required. A report, when requested, must be a new file.
These checks cover examples and identities, not the limiting RIP claim.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

CHECKS = Path(__file__).resolve().parent
ROOT = CHECKS.parent
TESTS = (
    "check_explicit_rip_parameters.py",
    "check_slope_sampler.py",
    "check_tensor_end_to_end.py",
    "check_tensor_frame.py",
    "check_sharp_line_support.py",
    "check_v3_frame_audit.py",
    "check_v3_global_audit.py",
    "check_v3_local_audit.py",
    "check_v3_slope_audit.py",
)


def fingerprints():
    files = [Path(__file__).resolve(), *(CHECKS / f for f in TESTS),
             *sorted(p for p in (ROOT / "proof").glob("*.tex") if p.name != "explicit_rip_zh.tex")]
    return {
        path.relative_to(ROOT).as_posix():
            hashlib.sha256(path.read_text(encoding="utf-8").encode("utf-8")).hexdigest()
        for path in files
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="New JSON file for the results")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions are needed. Remove -O and PYTHONOPTIMIZE.")
    if args.report and args.report.exists():
        raise SystemExit("Choose a new report path.")
    env = os.environ.copy()
    env.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
               VECLIB_MAXIMUM_THREADS="1", PYTHONHASHSEED="0", PYTHONUTF8="1",
               PYTHONIOENCODING="utf-8")
    env.pop("PYTHONOPTIMIZE", None)
    numpy = subprocess.check_output(
        [sys.executable, "-c", "import numpy; print(numpy.__version__)"], env=env, cwd=ROOT
    ).decode().strip()
    report = {
        "scope": "Finite arithmetic, example matrices and manuscript parameter checks only.",
        "python": platform.python_version(),
        "numpy": numpy,
        "files_sha256_lf": fingerprints(),
        "tests": {},
    }
    ok = True
    for filename in TESTS:
        print(f"Running {filename}", flush=True)
        start = time.monotonic()
        proc = subprocess.run([sys.executable, "-B", "-X", "utf8", filename], cwd=CHECKS,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        duration = round(time.monotonic() - start, 3)
        output = proc.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
        status = "PASS" if proc.returncode == 0 else "FAIL"
        report["tests"][filename] = {"status": status, "exit_code": proc.returncode,
                                     "seconds": duration, "stdout": output}
        print(output.rstrip(), flush=True)
        print(f"{status} ({duration}s)\n", flush=True)
        ok &= proc.returncode == 0
    if report["files_sha256_lf"] != fingerprints():
        raise RuntimeError("Source files changed during the checks")
    report["status"] = "PASS" if ok else "FAIL"
    if args.report:
        args.report.parent.mkdir(exist_ok=True, parents=True)
        with args.report.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(report, f, indent=2, ensure_ascii=False)
            f.write("\n")
    print(f"{report['status']} across {len(TESTS)} scripts")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
