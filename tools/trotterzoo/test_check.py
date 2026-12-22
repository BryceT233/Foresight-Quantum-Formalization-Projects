"""Regression tests for audit registration and proof dependencies."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools.trotterzoo import check


class AuditTests(unittest.TestCase):
    def test_invalid_paper_index_fails_before_compilation(self):
        for data, error in [('{}', 'Empty'), ('{"a": {}, "a": {}}', 'Duplicate'),
                            ('{"a": {"witness": "x", "witness": "y"}}', 'Duplicate')]:
            with self.subTest(data=data), patch.object(Path, "read_text", return_value=data):
                with self.assertRaisesRegex(ValueError, error):
                    check.run_audits(None)

    def test_both_registries_match_their_own_modules(self):
        targets = [("audit.ProductFormula", "p"), ("audit.Simulation", "s"),
                   ("audit.Measurement", "q"), ("audit.Carleman", "c")]
        check.check_registration(targets, {"p", "s"}, {"q"})
        for paper, quantum in [({"p"}, {"q"}), ({"s"}, {"q"}),
                               ({"p", "s", "q"}, {"q"}), ({"p", "s"}, set()),
                               ({"p", "s"}, {"q", "s"})]:
            with self.subTest(paper=paper, quantum=quantum), self.assertRaises(ValueError):
                check.check_registration(targets, paper, quantum)

    def test_only_proof_edges_count_towards_coverage(self):
        nodes = {
            "w": dict(module="audit.Simulation", kind="theorem",
                      typeDeps=[], valueDeps=["helper"], proofDeps=["helper"]),
            "helper": dict(typeDeps=["lib"], valueDeps=["lib"], proofDeps=[]),
            "lib": dict(module="FQFP.Test", kind="theorem",
                        typeDeps=[], valueDeps=[], proofDeps=[]),
        }
        claims = {"test": dict(relation="implies", scope="test", witness="w", library="lib")}
        self.assertEqual(check.reachable(nodes, ["w"], include_types=True), set(nodes))
        with self.assertRaisesRegex(ValueError, "proof does not use lib"):
            check.check_claims(nodes, claims)
        nodes["helper"]["proofDeps"] = ["lib"]
        check.check_claims(nodes, claims)

    def test_published_graph_keeps_original_edges(self):
        nodes = {
            "root": dict(signature="test", axioms=[], typeDeps=["t"], valueDeps=["v"],
                         proofDeps=[]),
            "t": dict(typeDeps=[], valueDeps=[], proofDeps=[]),
            "v": dict(typeDeps=[], valueDeps=[], proofDeps=[]),
        }
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            check.refresh(site, {"commit": "test"}, [], nodes, {"root"}, {})
            graph = json.loads((site / "dependencies.json").read_text(encoding="utf-8"))
        self.assertEqual(set(graph["nodes"]), {"root", "t", "v"})
        for node in graph["nodes"].values():
            self.assertNotIn("proofDeps", node)
