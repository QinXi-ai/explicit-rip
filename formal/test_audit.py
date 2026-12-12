"""Offline regression tests for the manifest and declaration checks.

The JSON fragments in these tests exercise only the input audit. They
do not constitute Lean proof exports and are not given to any checker.
"""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_export as export
import verify
from verify import no_collisions, recorded_objects


class AuditTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)

    def inspect(self, records, catalog=(), **kwargs):
        path = self.base / "fragments.ndjson"
        meta = {"meta": {"lean": {"githash": export.COMMIT}, "format": {"version": "3.1.0"}}}
        lines = [json.dumps(meta), *(r if isinstance(r, str) else json.dumps(r) for r in records)]
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return export.inspect(path, catalog, **kwargs)

    def test_noncanonical_extra_axiom(self):
        name = {"str": {"pre": 0, "str": "extra"}, "in": 1}
        for record in (' {"axiom":{"isUnsafe":false,"name":1}}',
                       '{"axiom" : {"name":1,"isUnsafe":false}}',
                       '{"\\u0061xiom":{"name":1,"isUnsafe":false}}'):
            with self.subTest(record=record), self.assertRaisesRegex(RuntimeError, "Unexpected axiom"):
                self.inspect([name, record])

    def test_duplicate_keys(self):
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            self.inspect(['{"bvar":5,"ie":3,"ie":4}'])

    def test_name_and_declaration_collisions(self):
        name = {"in": 1, "str": {"pre": 0, "str": "A"}}
        decl = {"thm": {"name": 1, "value": 0}}
        with self.assertRaisesRegex(RuntimeError, "Duplicate name ID"):
            self.inspect([name, name])
        with self.assertRaisesRegex(RuntimeError, "Duplicate or anonymous"):
            self.inspect([name, decl, decl])

    def test_unsafe_inductive(self):
        with self.assertRaisesRegex(RuntimeError, "Unexpected safety flag"):
            self.inspect([{"in": 1, "str": {"pre": 0, "str": "A"}},
                          {"inductive": {"ctors": [], "recs": [],
                                         "types": [{"name": 1, "isUnsafe": True}]}}])

    def test_mixed_record(self):
        with self.assertRaisesRegex(RuntimeError, "Malformed expression"):
            self.inspect([{"ie": 3, "axiom": {"name": 1}}])

    def test_machine_theorem_requirement(self):
        records, names = [], {(): 0}

        def add(kind, name):
            prefix = ()
            for part in name.split("."):
                full = prefix + (part,)
                if full not in names:
                    names[full] = len(names)
                    records.append({"str": {"pre": names[prefix], "str": part}, "in": names[full]})
                prefix = full
            records.append({kind: {"name": names[prefix], "value": 0, "isUnsafe": False}})

        for name in sorted(export.AXIOMS):
            add("axiom", name)
        add("thm", export.MACHINE_THEOREMS[0])
        with self.assertRaisesRegex(RuntimeError, "bit_rows_answer"):
            self.inspect(records, minimal=True)
        add("thm", export.MACHINE_THEOREMS[1])
        with self.assertRaisesRegex(RuntimeError, "numeric_answer"):
            self.inspect(records, minimal=True)
        add("thm", export.MACHINE_THEOREMS[2])
        self.assertEqual(self.inspect(records, minimal=True)["roots"], export.MACHINE_THEOREMS)
        records[-1] = {"def": records[-1]["thm"]}
        with self.assertRaisesRegex(RuntimeError, "Invalid theorem record"):
            self.inspect(records, minimal=True)

    def test_reference_isolation(self):
        original = export.reference_sources(True)
        self.assertEqual(original["modules"], 2)
        for name in export.SPEC_MODULES:
            path = verify.HERE / (name + ".lean")
            (self.base / path.name).write_bytes(path.read_bytes())
        with patch.object(verify, "HERE", self.base):
            self.assertEqual(original, export.reference_sources(True))
            path = self.base / "BitStatement.lean"
            text = path.read_text(encoding="utf-8")
            path.write_text("import PFR.Main\n" + text, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "additional dependencies"):
                export.reference_sources(True)
            (self.base / "Dummy.lean").write_text("", encoding="utf-8")
            path.write_text("import Dummy\n" + text, encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "additional dependencies"):
                export.reference_sources(True)

    def test_inductive_coverage(self):
        names = [{"str": {"pre": 0, "str": n}, "in": i + 1}
                 for i, n in enumerate(["Family", "Build", "Recur"])]
        ind = {"inductive": {"types": [{"name": 1}], "ctors": [{"name": 2}],
                              "recs": [{"name": 3}]}}
        with patch.object(export, "AXIOMS", set()), patch.object(export, "ROOTS", []), \
                patch.object(export, "EXTRA_THEOREMS", []):
            out = self.inspect([*names, ind], ["Family", "Build", "Recur"])
            self.assertEqual(out["catalog_coverage"], {"inductive": 1, "ctor": 1, "rec": 1})
            with self.assertRaisesRegex(RuntimeError, "Missing catalog declarations"):
                self.inspect([*names, ind], ["Family", "Another"])

    def test_comparison_scope(self):
        self.assertIn("MATCH answer, machine_answer, machine_rows_answer, bit_answer, bit_rows_answer",
                      export.match_message())
        self.assertIn("MATCH bit_answer, bit_rows_answer, numeric_answer", export.match_message(True))
        self.assertNotIn("machine_answer", export.match_message(True))
        self.assertNotIn("Expected.lean", export.tools_manifest(True))
        self.assertNotIn("ExportList.lean", export.tools_manifest(True))

    def test_object_binding(self):
        obj = self.base / "obj"
        obj.mkdir()
        item = obj / "A.olean"
        item.write_bytes(b"first")
        original = recorded_objects(obj, ["A"])
        item.write_bytes(b"second")
        self.assertNotEqual(original, recorded_objects(obj, ["A"]))
        (obj / "stale.olean").write_bytes(b"unexpected")
        with self.assertRaisesRegex(RuntimeError, "Unexpected or missing"):
            recorded_objects(obj, ["A"])
        with self.assertRaisesRegex(RuntimeError, "External collision"):
            no_collisions([obj], ["A"])

    def test_checker_messages(self):
        counts = {"thm": 17, "axiom": 3}
        for engine in set(export.ENGINES) - {"nanoda"}:
            self.assertFalse(export.accepts(engine, counts, ""))
        self.assertTrue(export.accepts("lean4lean", counts, "checked 17 declarations\n"))
        self.assertFalse(export.accepts("lean4lean", counts, "checked 16 declarations\n"))
        self.assertTrue(export.accepts("con-ron", counts, "con-ron: accepted 20 declarations (--verified)"))
        self.assertFalse(export.accepts("con-ron", counts, "con-ron: accepted 19 declarations (--verified)"))


if __name__ == "__main__":
    unittest.main()
