"""Make a reproducible source archive from a checked tree and its saved logs.

Use --refresh only when preparing a new release after verification.
Ordinary repacking preserves the original hashes. The large compressed
exports stay outside the zip file.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

from audit_evidence import DATA, HERE, ROOT, file_digest, read, text_hash
from check_export import ENGINES, SPEC_MODULES
from verify import example_files, require, sources

PDF = ROOT / "docs/pdf/explicit_rip.pdf"
OVERVIEW = ROOT / "docs/pdf/explicit_rip_zh.pdf"
PROOF = ROOT / "output/explicit_rip.ndjson.gz"
GOAL = ROOT / "output/explicit_rip_expected.ndjson.gz"


def other_sources():
    files = [ROOT / "README.md", ROOT / "EXPLICIT_RIP_RESULT.md", ROOT / "reproduce.py",
             ROOT / "proof/README.md", ROOT / "proof/explicit_rip_zh.tex", ROOT / "checks/README.md",
             ROOT / "docs/SHA256SUMS.txt", *(ROOT / "docs").rglob("*.md"),
             *(ROOT / "docs/assets").glob("*.svg"),
             *HERE.glob("*.md"),
             *HERE.glob("*.py"), *(HERE / "tools").glob("*.lean")]
    return sorted(files)


def entries():
    modules, _, _ = sources(None)
    files = [*(HERE / (stem + ".lean") for stem in modules), *example_files(),
             *(ROOT / f for f in read("finite.json")["files_sha256_lf"]),
             *other_sources(), PDF, OVERVIEW]
    files.extend(DATA / f for f in (
        "AllProofs.lean", "rebuild.json", "catalog.json", "finite.json", "files.json",
        "comparison.log", "kernel.log", "axioms.log", "windows-goal.json",
        "windows-replay.json", "windows-con-ron.log", "windows-comparison.log",
        "windows-build.json", "windows-machines.json", "linux-machines.json",
        "machines-replay.json", "machines-comparison.log", "machines-con-ron.log",
        "negative.json", "engines.json", "catalog-con-ron.log",
        "build-imports.json", "linux-imports.json", "windows-imports.json",
        "windows-spec-replay.json", "windows-spec-comparison.log", "windows-spec-con-ron.log"))
    files.extend(DATA / "replay" / (engine + ".log") for engine in ENGINES)
    require(len(files) == len(set(files)), "Duplicate release path")
    for path in sorted(files):
        require(path.resolve() == path and path.is_file(), f"Expected a regular file: {path}")
        data = path.read_bytes()
        name = path.relative_to(ROOT).as_posix()
        if path not in (PDF, OVERVIEW):
            data = data.replace(b"\r\n", b"\n")
            require(b"\x00" not in data, f"Unexpected binary file: {name}")
            data.decode("utf-8")
        yield name, data


def machine_entries():
    """Two local Lean modules, their comparison tools and the instructions."""
    names = [*(f"{n}.lean" for n in SPEC_MODULES), "reference.py", "check_export.py",
             "verify.py", "check_imports.py", "tools/CompareStatement.lean", "INDEPENDENT.md"]
    for name in sorted(names):
        content = (HERE / name).read_text(encoding="utf-8")
        if name == "INDEPENDENT.md":
            # Keep the released kit's inline TeX delimiters when repacking.
            content = re.sub(r"\$([^$\n]+)\$", r"\\(\1\\)", content)
            name = "README.md"
        yield name, content.encode("utf-8")
    yield "hashes.json", (json.dumps({
        "proof_sha256": read("catalog.json")["sha256"],
        "proof_gzip_sha256": read("files.json")["proof_gzip_sha256"],
        "reference_sha256": read("linux-machines.json")["sha256"],
    }, indent=2) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="A new zip file")
    parser.add_argument("--refresh", action="store_true", help="Recompute ancillary file hashes")
    parser.add_argument("--machines", action="store_true", help="Write the small specification kit")
    args = parser.parse_args()
    require(not args.out.exists(), "Choose a new archive path")
    require(not (args.refresh and args.machines), "Refresh the full release first")
    verify = [sys.executable, "-B", str(HERE / "audit_evidence.py")]
    if args.refresh:
        manifest = {
            "proof_gzip_sha256": file_digest(PROOF),
            "goal_gzip_sha256": file_digest(GOAL),
            "pdf_sha256": file_digest(PDF),
            "overview_sha256": file_digest(OVERVIEW),
            "extra_sources_sha256_lf": {
                p.relative_to(ROOT).as_posix(): text_hash(p) for p in other_sources()},
        }
        (DATA / "files.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n",
                                        encoding="utf-8", newline="\n")
        verify += ["--proof", str(PROOF), "--goal", str(GOAL)]
    subprocess.run(verify, check=True)
    require(set(read("files.json")["extra_sources_sha256_lf"]) ==
            {p.relative_to(ROOT).as_posix() for p in other_sources()}, "Ancillary file mismatch")
    args.out.parent.mkdir(exist_ok=True, parents=True)
    with zipfile.ZipFile(args.out, "x") as z:
        for name, data in (machine_entries() if args.machines else entries()):
            info = zipfile.ZipInfo(name)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(args.out) as z:
        require(z.testzip() is None, "Corrupt source archive")
        print(f"{len(z.namelist())} files, {args.out.stat().st_size} bytes, SHA-256 {file_digest(args.out)}")


if __name__ == "__main__":
    main()
