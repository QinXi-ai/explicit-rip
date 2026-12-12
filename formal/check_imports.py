"""Check each compiled source's direct imports with Lean's own header parser.

Run under the same lake env as reference.py or verify.py. Pass the directory
containing report.json. No project code is imported by this script.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

SPEC = {
    "RipStatement": ["Mathlib.Analysis.CStarAlgebra.Matrix",
                     "Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics",
                     "Mathlib.Data.Fintype.Powerset", "Mathlib.Data.Nat.Sqrt"],
    "BitStatement": ["Mathlib.Computability.TuringMachine.StackTuringMachine",
                     "Mathlib.Data.Nat.Size", "RipStatement"],
}
EXTRA = "Mathlib.Data.Nat.Sqrt"


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source(path):
    return path.read_text(encoding="utf-8")


def expected_graph(units):
    graph = {}
    for name, text in units.items():
        # In the larger build compare Lean's resolved files against the
        # exact simple import header syntax used by the build scheduler.
        imports = re.findall(r"^import ([A-Za-z_0-9.]+)\s*$", text, re.M)
        if name in SPEC:
            require(imports == SPEC[name], f"Changed imports in {name}")
        require(all(k in units or k.startswith("Mathlib.") or k == "PFR.Main"
                    for k in imports), f"Unrecognized module in {name}")
        graph[name] = imports
    require(set(SPEC) <= set(graph), "Missing specification")
    return graph


def check(directory):
    record = json.loads(source(directory / "report.json"))
    require(record["status"] == "PASS", "A completed build is required")
    minimal = record.get("scope") == "machines"
    if minimal:
        src = obj = directory / "spec"
        modules = sorted(SPEC)
        tree = record["sources"]["tree_sha256"]
    else:
        src, obj = directory / "src", directory / "obj"
        modules = sorted(record["modules_sha256_lf"])
        tree = record["source_tree_sha256"]
    units = {n: source(src / (n + ".lean")) for n in modules}
    hashes = {n: sha(text.encode()) for n, text in units.items()}
    require(sha(json.dumps(hashes, sort_keys=True).encode()) == tree, "Changed staged sources")
    graph = expected_graph(units)
    external = sorted({k for keys in graph.values() for k in keys} - set(units))
    if not minimal:
        require(record["upstream_imports"] == external, "Unrecorded external import")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require(sha(lean.read_bytes()) == record["compiler_sha256"], "Different Lean binary")
    paths = list(dict.fromkeys(Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *paths])))
    objects = {n: obj / (n + ".olean") for n in modules}
    for n in external:
        rel = Path(*n.split(".")).with_suffix(".olean")
        found = {p / rel for p in paths if (p / rel).is_file()}
        require(len(found) == 1, f"Missing or ambiguous external import {n}")
        objects[n] = found.pop()
    init = (prefix / "lib/lean/Init.olean").resolve(strict=True)

    def deps(text):
        proc = subprocess.run([lean, "--deps", "--stdin"], input=text.encode(), env=env,
                              stdout=subprocess.PIPE, check=True)
        files = [Path(p).resolve(strict=True) for p in proc.stdout.decode().splitlines()]
        require(init in files, "Missing implicit import Init")
        return [p for p in files if p != init]

    for name, imports in graph.items():
        actual = deps(units[name])
        expected = [objects[n].resolve(strict=True) for n in imports]
        require(actual == expected, f"Direct imports differ in {name}: {actual} vs {expected}")
    # A negative control for an indented header missed by a line-start scan.
    amended = "  import " + EXTRA + "\n" + units["BitStatement"]
    wanted = [objects[n].resolve(strict=True) for n in [EXTRA, *SPEC["BitStatement"]]]
    require(deps(amended) == wanted, "Failed to recognize an extra indented import")
    return {"status": "PASS", "modules": len(units), "tree_sha256": tree,
            "compiler_sha256": record["compiler_sha256"], "lean": record["lean"],
            "script_sha256_lf": sha(source(Path(__file__)).encode()),
            "direct_imports": graph, "extra_import_detected": EXTRA}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--out", type=Path, help="New report file")
    args = parser.parse_args()
    result = check(args.directory.resolve())
    if args.out:
        with args.out.open("x", encoding="utf-8", newline="\n") as f:
            json.dump(result, f, indent=2, sort_keys=True)
            f.write("\n")
    print(f'PASS for {result["modules"]} Lean import headers and the extra-import control')


if __name__ == "__main__":
    main()
