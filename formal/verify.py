"""Rebuild the Lean proofs in isolation and audit their declared dependencies.

The external project must be a checkout of teorth/pfr at PFR_REV below.
Use --prepare for its first build. Only Python's standard library is needed.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from graphlib import TopologicalSorter

PFR_REV = "33488bffbe72da5f8939701e89d1ccc0d6954ce6"
MATHLIB_REV = "b5247b08f113aa4b0a7e8d7eff83846c3a7c672b"
LEAN_VERSION = "4.37.0-rc1"
LEAN_REV = "0b77e12952ad39077d80d8bd6b66d601f225c321"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HERE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^import ([A-Za-z_0-9.]+)\s*$", re.M)
CHECK = re.compile(r"^#print axioms (\S+)\s*$", re.M)
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|"
    r"run_tac|run_cmd|declare_syntax_cat|elab|macro|syntax|extern)\b"
    r"|set_option\s+(?:warningAsError|warn\.sorry)\s+false"
)
AXIOMS = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_hash(path):
    return digest(path.read_text(encoding="utf-8").encode())


def tree_hash(units):
    hashes = {name: digest(text.encode("utf-8")) for name, text in units.items()}
    return digest(json.dumps(hashes, sort_keys=True).encode())


def direct_objects(paths, external):
    """Fingerprint the direct Lean imports, including split data when present."""
    files = {}
    for name in external:
        rel = Path(*name.split("."))
        found = {d / rel for d in paths if (d / rel).with_suffix(".olean").is_file()}
        require(len(found) == 1, f"Missing or ambiguous external import {name}")
        base = found.pop()
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
            path = base.with_suffix(suffix)
            if path.is_file():
                files[name + suffix] = digest(path.read_bytes())
    return files


def recorded_objects(obj, names):
    """Hash every compiled file. These ordinary modules emit one .olean each."""
    require(obj.is_dir() and not obj.is_symlink(), f"Unexpected object directory {obj}")
    expected = {name + ".olean" for name in names}
    actual = {path.name for path in obj.iterdir()}
    require(actual == expected, f"Unexpected or missing objects: {sorted(actual ^ expected)[:8]}")
    hashes = {}
    for filename in sorted(expected):
        path = obj / filename
        require(path.is_file() and not path.is_symlink(), f"Unexpected object {path}")
        hashes[filename] = digest(path.read_bytes())
    return hashes


def no_collisions(paths, names):
    for n in names:
        require(not any((d / f"{n}.olean").exists() for d in paths), f"External collision for {n}")


def child(argv, cwd, env, log=None):
    command = [str(x) for x in argv]
    result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    out = result.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    if log is not None:
        log.write_text(out, encoding="utf-8", newline="\n")
    require(result.returncode == 0, f"Failed ({result.returncode}) {command!r}\n{out[-8000:]}")
    return out.strip()


def sources(only):
    texts = {p.stem: p.read_text(encoding="utf-8") for p in sorted(HERE.glob("*.lean"))}
    require(texts, "No Lean modules found")
    imports = {n: set(IMPORT.findall(t)) for n, t in texts.items()}
    todo = list(only or texts)
    deps = {}
    external = set()
    while todo:
        n = todo.pop()
        if n in deps:
            continue
        require(n in texts, f"Missing local module {n}")
        t = texts[n]
        bad = BANNED.search(t)
        require(not bad, f"Source scan in {n} flagged {bad and bad.group()}")
        require(len(IMPORT.findall(t)) == len(re.findall(r"^import\s", t, re.M)),
                f"Unexpected import syntax in {n}")
        local = imports[n] & texts.keys()
        deps[n] = sorted(local)
        external.update(imports[n] - local)
        todo.extend(local)
    for package in external:
        require(package.startswith("Mathlib.") or package == "PFR.Main",
                f"Unexpected external import {package}")
    order = list(TopologicalSorter(dict(sorted(deps.items()))).static_order())
    checks = sorted({c for n in order for c in CHECK.findall(texts[n])})
    require(all(c.startswith("ExplicitRIP.") for c in checks), "Unexpected declaration prefix")
    return {n: texts[n] for n in order}, sorted(external), checks


def example_files():
    return sorted([HERE / "SignAlgorithm" / "Smoke.lean", *(HERE / "examples").glob("*.lean")])


def compile_proofs(units, compile_one, workers):
    """Start a unit only once all its local imports are complete."""
    graph = TopologicalSorter({
        key: sorted(set(IMPORT.findall(source)) & units.keys())
        for key, source in units.items()
    })
    graph.prepare()
    results = {}
    pending = {}
    ready = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            while ready and len(pending) < workers:
                key = ready.pop(0)
                print(f"[{1 + len(results) + len(pending)}/{len(units)}] {key}", flush=True)
                pending[pool.submit(compile_one, key)] = key
            done, _ = concurrent.futures.wait(
                pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in sorted(done, key=pending.get):
                key = pending.pop(task)
                results[key] = task.result()
                graph.done(key)
    return results["AllProofs"][0], {name + ".olean": pair[1] for name, pair in results.items()}


def upstream(pfr, env, external, args):
    def check_rev(path, rev):
        actual = child(["git", "rev-parse", "HEAD"], path, env)
        require(actual == rev, f"Revision mismatch for {path.name}, got {actual}")
        diff = child(["git", "status", "--porcelain", "--untracked-files=no"], path, env)
        require(not diff, f"Tracked changes in {path.name}\n{diff[:1500]}")

    check_rev(pfr, PFR_REV)
    manifest = json.loads((pfr / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = {item["name"]: item["rev"] for item in manifest["packages"]}
    require(pins.get("mathlib") == MATHLIB_REV, "Mathlib pin mismatch")
    lake = shutil.which("lake", path=env.get("PATH"))
    require(lake, "lake is not on PATH")
    if args.prepare:
        if not args.no_cache:
            # Use the pinned project to select archive hashes.
            subprocess.run([lake, "exe", "cache", "get", *external],
                           cwd=pfr, env=env, check=True)
        subprocess.run([lake, "build", *external], cwd=pfr, env=env, check=True)
    for name, rev in sorted(pins.items()):
        check_rev(pfr / ".lake" / "packages" / name, rev)
    py = ("import json,os,shutil;print(json.dumps([shutil.which('lean'),"
          "shutil.which('leanchecker'),os.environ['LEAN_PATH']]))")
    data = child([lake, "env", sys.executable, "-c", py], pfr, env)
    lean, checker, path = json.loads(data.splitlines()[-1])
    require(lean, "lake did not locate the Lean executable")
    version = child([lean, "--version"], pfr, env)
    require(LEAN_VERSION in version and LEAN_REV in version, f"Unexpected version {version}")
    paths = [Path(d).resolve() if Path(d).is_absolute() else (pfr / d).resolve()
             for d in path.split(os.pathsep) if d]
    for name in external:
        rel = Path(*name.split(".")).with_suffix(".olean")
        require(any((d / rel).is_file() for d in paths),
                f"External module {name} is missing. Use --prepare.")
    return lean, checker, paths, version, pins


def audit(text, expected, name):
    require(not re.search(r"\b(?:warning|error)(?:\([^)]+\))?:|sorryAx", text),
            f"Diagnostics in {name}\n{text[-4000:]}")
    found = {}
    for const, names in AXIOMS.findall(text):
        used = {x.strip() for x in names.split(",") if x.strip()}
        require(used <= ALLOWED, f"Unexpected axioms for {const}: {used - ALLOWED}")
        require(const not in found or found[const] == sorted(used),
                f"Inconsistent axiom reports for {const}")
        found[const] = sorted(used)
    missing = set(expected) - found.keys()
    require(not missing, f"Missing #print results in {name}: {sorted(missing)}")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pfr", type=Path, default=HERE.parent / "tmp" / "lean" / "pfr")
    parser.add_argument("--out", type=Path, help="New, empty build directory")
    parser.add_argument("--only", nargs="+", metavar="MODULE", help="Include the indicated dependency closures")
    parser.add_argument("--prepare", action="store_true", help="Build external dependencies")
    parser.add_argument("--no-cache", action="store_true", help="Skip the mathlib binary cache")
    parser.add_argument("--kernel", action="store_true", help="Also replay the entire import closure with leanchecker")
    parser.add_argument("--examples", action="store_true", help="Run the optional small executable checks")
    parser.add_argument("--scan", action="store_true", help="Inspect source dependency order only")
    parser.add_argument("--threads", type=int, default=2, help="Lean worker threads per process")
    parser.add_argument("--jobs", type=int, default=1, help="Maximum concurrent module builds")
    args = parser.parse_args()
    require(args.jobs > 0 and args.threads > 0, "Expected positive worker counts")
    require(not (args.only and args.examples), "--examples uses the full collection of modules")
    verifier = Path(__file__).resolve()
    verifier_hash = source_hash(verifier)
    texts, external, checks = sources(args.only)
    hashes = {n: digest(t.encode()) for n, t in texts.items()}
    fingerprint = tree_hash(texts)
    print(f"{len(texts)} modules, {len(checks)} distinct axiom queries, sources {fingerprint}", flush=True)
    if args.scan:
        print(" ".join(external))
        return
    start = time.monotonic()
    pfr = args.pfr.resolve()
    env = os.environ.copy()
    for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(var, None)
    env["LEAN_NUM_THREADS"] = str(args.threads)
    env["LEAN_ABORT_ON_PANIC"] = "1"
    lean, checker, paths, version, pins = upstream(pfr, env, external, args)
    no_collisions(paths, [*texts, "AllProofs"])
    imports = direct_objects(paths, external)
    compiler_digest = digest(Path(lean).read_bytes())
    checker_digest = digest(Path(checker).read_bytes()) if args.kernel and checker else None
    build = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="rip-lean-"))
    build.mkdir(parents=True, exist_ok=True)
    require(not any(build.iterdir()), f"Choose an empty directory, {build} already has contents")
    print(version, flush=True)
    print(f"Isolated build in {build}", flush=True)
    src, obj, logs = [build / d for d in ("src", "obj", "logs")]
    for d in (src, obj, logs):
        d.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *paths]))
    combined = "\n".join([*(f"import {n}" for n in texts), "",
                          *(f"#print axioms {c}" for c in checks), ""])
    units = {**texts, "AllProofs": combined}
    for n, text in units.items():
        (src / f"{n}.lean").write_text(text, encoding="utf-8", newline="\n")

    def compile_one(n):
        out = child([lean, "-DwarningAsError=true", "-o", obj / f"{n}.olean", f"{n}.lean"],
                    src, env, logs / f"{n}.log")
        return audit(out, CHECK.findall(units[n]), n), digest((obj / f"{n}.olean").read_bytes())

    found, objects = compile_proofs(units, compile_one, args.jobs)
    require(set(found) == set(checks), "Unexpected set of declarations in aggregate audit")
    examples = {}
    if args.examples:
        for path in example_files():
            rel = path.relative_to(HERE).as_posix()
            print(f"Executing {rel}", flush=True)
            code = path.read_text(encoding="utf-8")
            require(not BANNED.search(code), f"Source scan flagged {rel}")
            target = src / rel
            target.parent.mkdir(exist_ok=True)
            target.write_text(code, encoding="utf-8", newline="\n")
            out = child([lean, "-DwarningAsError=true", rel], src, env, logs / (path.stem + ".log"))
            audit(out, CHECK.findall(code), rel)
            examples[rel] = {"sha256_lf": digest(code.encode()),
                             "guard_count": len(re.findall(r"^#guard\s", code, re.M))}
    require(recorded_objects(obj, units) == objects, "Compiled objects changed during the build")
    no_collisions(paths, units)
    if args.kernel:
        require(checker, "leanchecker not installed")
        print("Replaying all declarations with leanchecker --fresh", flush=True)
        msg = child([checker, "--fresh", "-v", "AllProofs"], src, env, logs / "replay.log")
        require(msg == "replaying AllProofs with --fresh", f"Unexpected kernel replay log: {msg}")
    require(recorded_objects(obj, units) == objects, "Compiled objects changed during replay")
    repeat_env = env.copy()
    repeat_env.pop("LEAN_PATH", None)
    repeated = upstream(pfr, repeat_env, external, argparse.Namespace(prepare=False))
    require(repeated == (lean, checker, paths, version, pins), "Upstream environment changed")
    require(direct_objects(paths, external) == imports, "A direct import changed")
    require(digest(Path(lean).read_bytes()) == compiler_digest, "Compiler changed")
    if args.kernel:
        require(digest(Path(checker).read_bytes()) == checker_digest, "Kernel checker changed")
    require(source_hash(verifier) == verifier_hash, "Verifier changed during the build")
    for n, t in units.items():
        require((src / f"{n}.lean").read_text(encoding="utf-8") == t,
                f"Staged source changed during the rebuild: {n}")
    for n, t in texts.items():
        require((HERE / f"{n}.lean").read_text(encoding="utf-8") == t,
                f"Local source changed during the rebuild: {n}")
    if not args.only:
        require(set(texts) == {p.stem for p in HERE.glob("*.lean")},
                "Module set changed during the rebuild")
    for rel, info in examples.items():
        require(digest((HERE / rel).read_text(encoding="utf-8").encode()) == info["sha256_lf"],
                f"Example changed during the rebuild: {rel}")
    report = {"status": "PASS", "lean": version, "pfr": PFR_REV, "dependencies": pins,
              "upstream_imports": external, "direct_imports_sha256": imports,
              "module_count": len(texts), "axiom_queries": len(checks),
              "source_tree_sha256": fingerprint, "modules_sha256_lf": hashes,
              "combined_axioms": found, "kernel_replay": args.kernel,
              "examples": examples, "jobs": args.jobs, "threads": args.threads,
              "combined_source_sha256_lf": digest(combined.encode()),
              "verifier_sha256_lf": verifier_hash,
              "objects_sha256": dict(sorted(objects.items())),
              "object_tree_sha256": digest(json.dumps(objects, sort_keys=True).encode()),
              "compiler_sha256": compiler_digest, "checker_sha256": checker_digest,
              "selected_roots": args.only, "elapsed_seconds": round(time.monotonic() - start, 2)}
    (build / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                                       encoding="utf-8", newline="\n")
    print(f"PASS in {report['elapsed_seconds']}s. See {build / 'report.json'}", flush=True)


if __name__ == "__main__":
    main()

