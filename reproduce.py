"""Check the local evidence, repeat finite tests or replay the released proof.

Python 3.10+ suffices for the default offline audit. Only --replay without
--exports uses the network. See docs/README.md for the independent build.
"""
from __future__ import annotations

import argparse
import hashlib
import http.client
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parent
WORK = ROOT / "work"
EVIDENCE = ROOT / "formal" / "evidence"
URL = "https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/"
FILES = ("explicit_rip.ndjson.gz", "explicit_rip_expected.ndjson.gz")


def run(script, *args):
    print(f"\n== {script} ==", flush=True)
    subprocess.run([sys.executable, "-B", "-X", "utf8", str(ROOT / script), *args],
                   cwd=ROOT, check=True)


def fetch(name, partial):
    digest = hashlib.sha256()
    received = 0
    mib = 1024 * 1024
    with urllib.request.urlopen(URL + name, timeout=120) as src, partial.open("wb") as out:
        for block in iter(lambda: src.read(mib), b""):
            digest.update(block)
            out.write(block)
            received += len(block)
            if received % (16 * mib) == 0:
                print(f"  {received // mib} MiB received", flush=True)
        length = src.headers.get("Content-Length")
        if length and received != int(length):
            raise ConnectionError(f"Received {received} of {length} bytes")
    return digest.hexdigest()


def download(directory, name, expected):
    """Retry transient network errors, then verify the digest before caching."""
    target = directory / name
    if target.is_file():
        return  # audit_evidence.py checks cached and user-supplied files as well.
    directory.mkdir(parents=True, exist_ok=True)
    print(f"Downloading {name} from the verification release", flush=True)
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        partial = Path(tmp) / name
        for attempt in range(3):
            try:
                actual = fetch(name, partial)
                break
            except (urllib.error.URLError, http.client.IncompleteRead, TimeoutError, ConnectionError) as error:
                if isinstance(error, urllib.error.HTTPError) and error.code < 500 and error.code not in (408, 429):
                    raise
                if attempt == 2:
                    raise
                print(f"  {error}. Retrying {name} ({attempt + 2}/3)", flush=True)
                time.sleep(2 ** attempt)
        if actual != expected:
            raise SystemExit(f"SHA-256 mismatch for {name}. The download was discarded.")
        partial.replace(target)
        print(f"  SHA-256 verified for {name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--finite", action="store_true", help="Run nine finite tests (NumPy)")
    parser.add_argument("--exports", type=Path, metavar="DIR",
                        help="Use and verify the two local .ndjson.gz files, without downloading")
    parser.add_argument("--replay", action="store_true",
                        help="Compare six goals and replay with con-ron (Lean 4.37.0-rc1)")
    parser.add_argument("--bin", type=Path, metavar="DIR",
                        help="Path to the pinned Lean release's bin directory for --replay")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run with assertions enabled, without -O or PYTHONOPTIMIZE.")
    if args.bin and not args.replay:
        parser.error("--bin requires --replay")
    if args.finite and importlib.util.find_spec("numpy") is None:
        parser.error("NumPy is required for --finite. Run python -m pip install numpy.")
    folder = args.exports.resolve() if args.exports else WORK / "downloads"
    tool_args = []
    if args.replay:
        location = str(args.bin.resolve()) if args.bin else None
        if location:
            tool_args = ["--bin", location]
        for tool in ("lean", "con-ron"):
            if not shutil.which(tool, path=location):
                parser.error(f"Missing {tool}. Use --bin with the Lean 4.37.0-rc1 bin directory.")
        if not args.exports:
            hashes = json.loads((EVIDENCE / "files.json").read_text(encoding="utf-8"))
            for name, kind in zip(FILES, ("proof", "goal")):
                download(folder, name, hashes[kind + "_gzip_sha256"])

    inputs = []
    if args.replay or args.exports:
        for flag, name in zip(("--proof", "--goal"), FILES):
            if not (folder / name).is_file():
                parser.error(f"Missing {folder / name}")
            inputs.extend([flag, folder / name])

    if args.replay:
        WORK.mkdir(exist_ok=True)
        run_dir = Path(tempfile.mkdtemp(prefix="replay-", dir=WORK))
        print(f"Replay logs: {run_dir}", flush=True)
        with tempfile.TemporaryDirectory(dir=run_dir) as tmp:
            proof, goal = Path(tmp) / "proof.ndjson", Path(tmp) / "expected.ndjson"
            run("formal/audit_evidence.py", *inputs, "--extract", proof, "--extract-goal", goal)
            run("formal/check_export.py", "--catalog", "--file", proof, "--expected", goal,
                "--out", run_dir / "check", "--engines", "con-ron", *tool_args)
    else:
        run("formal/audit_evidence.py", *inputs)
    run("formal/test_audit.py")
    if args.finite:
        run("checks/check_rip.py")
    if args.replay:
        print(f"\nPASS: six statements compared and con-ron accepted the proof. {run_dir / 'check/report.json'}")
    else:
        print("\nPASS: offline checks complete. Use --replay to run the proof checker.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
    except (OSError, http.client.HTTPException) as error:
        sys.exit(f"Could not complete verification: {error}")
