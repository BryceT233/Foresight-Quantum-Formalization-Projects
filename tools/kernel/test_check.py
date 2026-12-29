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

    def index(self, *rows, roots=("target",), version="3.2.0"):
        path = self.directory / "fixture.ndjson"
        data = [{"meta": {"format": {"version": version}}},
                {"in": 1, "str": {"pre": 0, "str": "target"}}, *rows]
        path.write_text("".join(json.dumps(row) + "\n" for row in data), encoding="utf-8")
        return index_export(path, roots)

    def test_requires_review_of_other_export_formats(self):
        with self.assertRaisesRegex(ValueError, "export format"):
            self.index({"thm": {"name": 1}}, version="3.3.0")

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
        _, decls, _, records = self.index(
            {"in": 2, "str": {"pre": 0, "str": "Unit"}},
            {"in": 3, "str": {"pre": 2, "str": "unit"}},
            {"in": 4, "str": {"pre": 2, "str": "rec"}},
            {"in": 5, "str": {"pre": 0, "str": "Other"}},
            {"inductive": {"types": [{"name": 2}, {"name": 5}], "ctors": [{"name": 3}],
                           "recs": [{"name": 4}]}},
            {"thm": {"name": 1}})
        self.assertEqual(records, 2)
        self.assertEqual(decls, {"Unit": "inductive", "Other": "inductive", "Unit.unit": "ctor",
                                 "Unit.rec": "rec", "target": "thm"})

    def test_verified_checkers_accept_the_exact_count(self):
        for name in ("con-leche", "con-ron"):
            result = subprocess.CompletedProcess([], 0, stderr="stats\n",
                stdout=f"{name}: accepted 4 declarations (--verified)\n")
            with self.subTest(name=name), patch("subprocess.run", return_value=result) as run:
                check(self.directory, {name: Path(name)}, 4)
                self.assertIn("--verified", run.call_args.args[0])

    def test_errors_and_incomplete_checks_cannot_pass(self):
        for checker, code, message, negative in [
                ("lean", 1, "could not parse", True),
                ("con-leche", 101, "worker panicked from resource exhaustion", True),
                ("con-ron", 1, "con-ron: rejected: malformed input (--verified)", True),
                ("lean", 0, "Lean default kernel accepts the solution", True),
                ("con-ron", 0, "con-ron: accepted 3 declarations (--verified)", False),
                ("con-leche", 0, "con-leche: accepted 4 declarations (--trusted)", False),
                ("con-ron", 0, "con-ron: accepted 4 declarations (--verified), skipping 2", False),
                ("lean", 1, "Lean default kernel accepts the solution", False)]:
            result = subprocess.CompletedProcess([], code, stdout="" if negative else message,
                                                 stderr=message if negative else "")
            with self.subTest(message=message), patch("subprocess.run", return_value=result):
                with self.assertRaisesRegex(ValueError, "Unexpected"):
                    check(self.directory, {checker: Path(checker)}, 4, negative)
