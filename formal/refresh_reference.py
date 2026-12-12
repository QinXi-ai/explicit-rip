"""Independently export all six goals from an existing reference build.

Reuse checked objects for unchanged imports. Compile BitStatement afresh.
No module other than the aggregate in the old build may import it.
For a first build see reference.py and README.md.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
from check_export import (SPEC_IMPORTS, PROPOSITION, digest, reference_sources,
                          spec_export, tools_manifest)
from verify import (HERE, IMPORT, child, direct_objects, no_collisions, recorded_objects,
                    require, source_hash, sources, tree_hash, upstream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("build", "pfr", "out"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    build, pfr, out = args.build.resolve(), args.pfr.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    obj = out / "obj"
    obj.mkdir()
    record = build / "report.json"
    base_hash = digest(record)
    base = json.loads(record.read_text(encoding="utf-8"))
    units, deps, _ = sources(SPEC_IMPORTS)
    module = "BitStatement"
    require(base["status"] == "PASS" and base["selected_roots"] == SPEC_IMPORTS and
            base["verifier_sha256_lf"] == source_hash(HERE / "verify.py") and
            base["upstream_imports"] == deps and set(units) == set(base["modules_sha256_lf"]),
            "Unexpected base for the incremental export")
    require(recorded_objects(build / "obj", [*units, "AllProofs"]) == base["objects_sha256"],
            "Object mismatch")
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    for k in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(k, None)
    lean, _, paths, version, pins = upstream(pfr, env, deps, argparse.Namespace(prepare=False))
    lean = Path(lean)
    require(base["lean"] == version and base["compiler_sha256"] == digest(lean) and
            pins == base["dependencies"] and direct_objects(paths, deps) == base["direct_imports_sha256"],
            "Different toolchain or imports")
    no_collisions(paths, [*units, "AllProofs"])
    for n, text in units.items():
        file = n + ".lean"
        if n != module:
            require(source_hash(HERE / file) == base["modules_sha256_lf"][n] ==
                    source_hash(build / "src" / file) and module not in IMPORT.findall(text),
                    f"Unexpected change or dependency at {n}")
            shutil.copyfile(build / "obj" / (n + ".olean"), obj / (n + ".olean"))
    src = out / "spec"
    src.mkdir()
    (src / "BitStatement.lean").write_text(units[module], encoding="utf-8", newline="\n")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *paths]))
    child([lean, "-DwarningAsError=true", "-o", obj / "BitStatement.olean", "BitStatement.lean"], src, env)
    objects = recorded_objects(obj, units)
    require(all(v == base["objects_sha256"][k] for k, v in objects.items()
                if k != "BitStatement.olean"), "Reused object mismatch")
    exporter = lean.with_name("leanexport" + lean.suffix)
    goal = spec_export(lean, exporter, [obj, *paths], env, out)
    closure = reference_sources()
    require(closure["tree_sha256"] == tree_hash(units) and digest(record) == base_hash and
            objects == recorded_objects(obj, units) and direct_objects(paths, deps) == base["direct_imports_sha256"],
            "Reference changed during export")
    report = {"scope": "all", "lean": version, "compiler_sha256": digest(lean),
              "leanexport_sha256": digest(exporter), "sources": closure,
              "script_sha256_lf": source_hash(Path(__file__)), "tools_sha256_lf": tools_manifest(),
              "incremental": {"recompiled": [module], "reused": len(units)-1,
                              "objects_sha256": objects}, "build_sha256": base_hash,
              "expected_source_sha256_lf": source_hash(PROPOSITION), "sha256": digest(goal),
              "bytes": goal.stat().st_size, "status": "PASS"}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("PASS", report["bytes"], report["sha256"])


if __name__ == "__main__":
    main()
