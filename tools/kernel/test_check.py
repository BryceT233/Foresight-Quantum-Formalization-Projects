"""Small regressions for the declaration index and checker verdicts."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tools.kernel.check import check, index_export


class ProofBundleTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)

    def index(self, *rows, roots=("target",)):
        path = self.directory / "fixture.ndjson"
        data = [{"meta": {"format": {"version": "3.1.0"}}},
                {"in": 1, "str": {"pre": 0, "str": "target"}}, *rows]
        path.write_text("".join(json.dumps(row) + "\n" for row in data), encoding="utf-8")
        return index_export(path, roots)

    def test_only_theorems_can_be_targets(self):
        for kind in ("def", "opaque"):
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "Missing theorem"):
                self.index({kind: {"name": 1}})
        with self.assertRaisesRegex(ValueError, "Empty selection"):
            self.index(roots=())
        with self.assertRaisesRegex(ValueError, "Missing theorem"):
            self.index({"thm": {"name": 1}}, roots=("target", "missing"))

    def test_rejects_unexpected_or_duplicate_declarations(self):
        for row in [{"axiom": {"name": 1}}, {"def": {"name": 1, "safety": "partial"}},
                    {"thm": {"name": 1, "isUnsafe": True}}]:
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "axiom|Unsafe"):
                self.index(row)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            self.index({"thm": {"name": 1}}, {"thm": {"name": 1}})

    def test_inductive_components_are_counted(self):
        _, decls, _ = self.index(
            {"in": 2, "str": {"pre": 0, "str": "Unit"}},
            {"in": 3, "str": {"pre": 2, "str": "unit"}},
            {"in": 4, "str": {"pre": 2, "str": "rec"}},
            {"inductive": {"types": [{"name": 2}], "ctors": [{"name": 3}],
                           "recs": [{"name": 4}]}},
            {"thm": {"name": 1}})
        self.assertEqual(decls, {"Unit": "inductive", "Unit.unit": "ctor",
                                 "Unit.rec": "rec", "target": "thm"})

    def test_errors_and_incomplete_checks_cannot_pass(self):
        for checker, code, message, negative in [
                ("lean", 1, "could not parse", True),
                ("nanoda", 101, "worker panicked from resource exhaustion", True),
                ("lean", 0, "Lean default kernel accepts the solution", True),
                ("nanoda", 0, "Checked 3 declarations with no errors", False),
                ("nanoda", 0, "Checked 4 declarations with no errors, skipping 2", False),
                ("lean", 1, "Lean default kernel accepts the solution", False)]:
            result = subprocess.CompletedProcess([], code, stdout=message)
            with self.subTest(message=message), patch("subprocess.run", return_value=result):
                with self.assertRaisesRegex(ValueError, "Unexpected"):
                    check(self.directory, {checker: Path(checker)}, 4, negative)
