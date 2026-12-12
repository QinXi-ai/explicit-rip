"""Export the three TM2 goals without compiling any construction module.

Run in an environment with a prepared Mathlib on LEAN_PATH, for example
under 'lake env'. With --build, instead check an isolated reference build
and export all six goals, including the one that names the programs.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from check_export import (COMMIT, PROPOSITION, SPEC_IMPORTS, SPEC_MODULES,
                          digest, reference_sources, spec_export, tools_manifest, verify_tree)
from verify import (HERE, child, direct_objects, no_collisions, require, source_hash,
                    sources, tree_hash, upstream)


def compile_spec(env, out):
    """The release tools and a prebuilt Mathlib are sufficient in this mode."""
    lean = shutil.which("lean", path=env.get("PATH"))
    require(lean and env.get("LEAN_PATH"), "Run under 'lake env' with the pinned Mathlib")
    prefix = Path(child([lean, "--print-prefix"], Path.cwd(), env))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    paths = list(dict.fromkeys(Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p))
    no_collisions(paths, SPEC_MODULES)
    version = child([lean, "--version"], out, env)
    require(COMMIT in version, f"Unexpected Lean release {version}")
    units, deps, _ = sources([SPEC_IMPORTS[0]])
    require(set(units) == SPEC_MODULES and all(d.startswith("Mathlib.") for d in deps),
            "Expected precisely two project modules with Mathlib imports")
    external = direct_objects(paths, deps)
    obj = out / "spec"
    obj.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *paths]))
    for name, text in units.items():
        print(f"Compiling {name}", flush=True)
        (obj / f"{name}.lean").write_text(text, encoding="utf-8", newline="\n")
        subprocess.run([lean, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=obj, env=env, check=True)
    require(external == direct_objects(paths, deps), "Mathlib imports changed during compilation")
    return lean, [obj, *paths], version, {"modules": len(units), "tree_sha256": tree_hash(units)}


def reference_build(build, pfr, env):
    """Use a separate source build whose module list is exactly the reference closure."""
    for k in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(k, None)
    report = verify_tree(build, [], reference=True)
    lean, _, paths, version, pins = upstream(pfr, env, report["upstream_imports"],
                                             argparse.Namespace(prepare=False))
    require(version == report["lean"] and pins == report["dependencies"]
            and digest(Path(lean)) == report["compiler_sha256"], "Unexpected toolchain")
    no_collisions(paths, [*report["modules_sha256_lf"], "AllProofs"])
    require(direct_objects(paths, report["upstream_imports"]) == report["direct_imports_sha256"],
            "Changed imports in reference build")
    paths = [build / "obj", *paths]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    return Path(lean), paths, version, {"modules": report["module_count"],
                                        "tree_sha256": report["source_tree_sha256"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="Fresh directory for the export")
    parser.add_argument("--build", type=Path, help="verify.py --only BitStatement MinskyRowsStatement BaseOrder output")
    parser.add_argument("--pfr", type=Path, help="Pinned PFR checkout, used only with --build")
    args = parser.parse_args()
    require(bool(args.build) == bool(args.pfr), "Use --build and --pfr together")
    out = args.out.resolve()
    out.mkdir(exist_ok=False, parents=True)
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    env.setdefault("LEAN_NUM_THREADS", "2")
    minimal = not args.build
    stamps = tools_manifest(minimal)
    script = source_hash(HERE / "reference.py")
    if minimal:
        lean, paths, version, closure = compile_spec(env, out)
    else:
        build = args.build.resolve()
        lean, paths, version, closure = reference_build(build, args.pfr.resolve(), env)
        build_hash = digest(build / "report.json")
    require(closure == reference_sources(minimal), "Unexpected sources in reference build")
    exporter = lean.with_name("leanexport" + lean.suffix)
    compiler_hash, exporter_hash = digest(lean), digest(exporter)
    goal = spec_export(lean, exporter, paths, env, out, machines=minimal)
    require(goal.stat().st_size > 0, "Empty reference export")
    report = {"scope": "machines" if minimal else "all", "lean": version,
              "compiler_sha256": compiler_hash, "leanexport_sha256": exporter_hash,
              "sources": closure, "script_sha256_lf": script, "tools_sha256_lf": stamps,
              "sha256": digest(goal), "bytes": goal.stat().st_size}
    if not minimal:
        require(verify_tree(build, [], reference=True)["status"] == "PASS" and
                build_hash == digest(build / "report.json"), "Changed reference build")
        report.update(expected_source_sha256_lf=source_hash(PROPOSITION), build_sha256=build_hash)
    require(closure == reference_sources(minimal) and stamps == tools_manifest(minimal)
            and script == source_hash(HERE / "reference.py"), "Reference inputs changed")
    require(compiler_hash == digest(lean) and exporter_hash == digest(exporter),
            "Changed compiler or exporter")
    report["status"] = "PASS"
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n",
                                     encoding="utf-8", newline="\n")
    print(f"Exported {goal} ({report['bytes']} bytes), SHA-256 {report['sha256']}")


if __name__ == "__main__":
    main()
