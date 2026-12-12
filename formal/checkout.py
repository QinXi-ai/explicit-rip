"""Fetch just the pinned commits for a fresh Lean proof build.

This optional helper uses Git to create shallow, detached checkouts. Existing
repositories must already be on the requested commit. It never changes
branches or deletes files, and can resume an interrupted initial fetch.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import time

from verify import LEAN_VERSION, MATHLIB_REV, PFR_REV, require


def git(root, *args, check=True):
    return subprocess.run(["git", "-c", "core.autocrlf=false", *args], cwd=root,
                          check=check, capture_output=True, encoding="utf-8", errors="replace")


def fetch(root, url, rev):
    require(re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", url), f"Unexpected URL {url}")
    require(re.fullmatch("[0-9a-f]{40}", rev), f"Expected a full commit ID at {root}")
    print(f"{root.name} {rev}", flush=True)
    root.mkdir(parents=True, exist_ok=True)
    if not any(root.iterdir()):
        git(root, "init", "-q")
        git(root, "remote", "add", "origin", url)
    require((root / ".git").is_dir(), f"Expected a Git checkout or empty directory at {root}")
    # Read the stored URL. Git may rewrite it for a local HTTPS or SSH mirror.
    require(git(root, "config", "--local", "--get", "remote.origin.url").stdout.strip().removesuffix(".git")
            == url.removesuffix(".git"), f"Unexpected repository at {root}")
    head = git(root, "rev-parse", "--verify", "HEAD", check=False)
    if head.returncode == 0:
        require(head.stdout.strip() == rev, f"Use a new directory. {root} is on a different revision")
    else:
        require(all(item.name == ".git" for item in root.iterdir()),
                f"Refusing to check out into a nonempty working tree at {root}")
        for attempt in range(3):
            opt = ["-c", "http.version=HTTP/1.1"] if attempt else []
            proc = git(root, *opt, "fetch", "--quiet", "--depth=1", "--no-tags", "origin", rev,
                       check=False)
            if proc.returncode == 0:
                break
            print(proc.stderr.strip(), flush=True)
            if attempt == 2:
                proc.check_returncode()
            time.sleep(2 ** attempt)
        git(root, "checkout", "--quiet", "--detach", rev)
    require(git(root, "rev-parse", "HEAD").stdout.strip() == rev, f"Checkout mismatch for {root}")
    require(not git(root, "status", "--porcelain", "--untracked-files=no").stdout.strip(),
            f"Tracked changes at {root}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pfr", type=Path, required=True, help="Fresh destination for teorth/pfr")
    root = parser.parse_args().pfr.resolve()
    fetch(root, "https://github.com/teorth/pfr.git", PFR_REV)
    require((root / "lean-toolchain").read_text().strip() == f"leanprover/lean4:v{LEAN_VERSION}",
            "Unexpected toolchain")
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    require(manifest["packagesDir"] == ".lake/packages", "Unexpected package directory")
    pins = {item["name"]: item["rev"] for item in manifest["packages"]}
    require(pins["mathlib"] == MATHLIB_REV, "Unexpected mathlib pin")
    for item in manifest["packages"]:
        name = item["name"]
        require(item["type"] == "git" and re.fullmatch(r"[\w-]+", name), "Unexpected package")
        fetch(root / ".lake" / "packages" / name, item["url"], item["rev"])
    print(f"Pinned PFR and {len(pins)} dependencies are ready in {root}")


if __name__ == "__main__":
    main()
