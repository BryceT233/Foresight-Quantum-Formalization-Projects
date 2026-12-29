"""Check library integrity and independent statements. Optionally refresh TrotterZoo.

Run from FQFP after lake build FQFP, with lake env python tools/trotterzoo/check.py.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "audit"
PAPER_MODULES = {"audit.ProductFormula", "audit.Simulation"}
LEAN = ["lean", "-DwarningAsError=true"]
SUFFIX = {"constant": "strict", "assumptions": "weaker_assumptions",
          "scope": "broader_scope", "rate": "faster_rate"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def evidence_names(claim):
    if claim["relation"] == "review":
        return []
    names = [claim["witness"], *claim.get("support", [])]
    if claim["relation"] == "equivalent":
        names.append(claim["iff"])
    return names + [change["witness"] for change in claim.get("improvements", [])]


def quantum_claims(index):
    """Keep the original claim and its repair under one source and convention."""
    require(index, "Empty quantum information index")
    for key, entry in index.items():
        require(entry["title"].strip() and entry["convention"].strip(),
                f"{key}: supply a title and conventions")
        status = entry["status"]
        require(status in {"proved", "refuted", "partial"}, f"{key}: invalid status")
        require(("gap" in entry) == (status == "partial"), f"{key}: check the partial result")
        if status == "partial":
            require(entry["gap"].strip(), f"{key}: describe the missing result")
        require(("correction" in entry) == (status == "refuted"),
                f"{key}: pair the refutation and corrected result")
        yield key, entry
        if status == "refuted":
            fix = entry["correction"]
            require(fix["status"] == "corrected" and fix["statement"] != entry["statement"],
                    f"{key}: supply a distinct corrected statement")
            yield key + ".correction", fix


def unique_fields(pairs):
    """Reject duplicate theorem names as well as duplicate index keys and fields."""
    fields = {}
    for key, value in pairs:
        require(key not in fields, f"Duplicate audit index key {key}")
        fields[key] = value
    return fields


def check_registration(targets, witnesses, indexed):
    """Check both directions, keeping the paper and quantum registries separate."""
    paper = {name for module, name in targets if module in PAPER_MODULES}
    quantum = {name for module, name in targets
               if module not in PAPER_MODULES and module != "audit.Carleman"}
    for path, expected, actual in [("claims.json", paper, witnesses),
                                   ("quantum.json", quantum, indexed)]:
        require(not expected - actual, f"Missing from audit/{path}: {sorted(expected - actual)}")
        require(not actual - expected, f"Unexpected in audit/{path}: {sorted(actual - expected)}")


def quantum_evidence(index):
    """Classify every indexed signature and check each cited result in the proof body."""
    claims, comparisons, levels = {}, [], {}

    def register(key, name, level):
        require(isinstance(name, str) and name and not any(c.isspace() for c in name),
                f"{key}: expected a Lean declaration name")
        require(level in ("physical", "concrete"),
                f"{key}: mark {name} as physical or concrete")
        require(levels.setdefault(name, level) == level, f"{key}: conflicting levels for {name}")

    for key, row in quantum_claims(index):
        register(key, row["witness"], row.get("level"))
        require(isinstance(row.get("library"), dict) and row["library"],
                f"{key}: map each library theorem to its level")
        for i, (theorem, level) in enumerate(row["library"].items()):
            register(key, theorem, level)
            require(f"{key}.{i}" not in claims, f"{key}: colliding correction and entry names")
            claims[f"{key}.{i}"] = dict(relation="implies", scope=row["scope"],
                                         witness=row["witness"], library=theorem)
        erratum = row["status"] in {"refuted", "corrected"}
        require(("statement" in row) == erratum, f"{key}: check the erratum statement")
        if erratum:
            register(key, row["statement"], row["level"])
            comparisons.append(f"{row['status']} {row['witness']} {row['statement']}")
    return claims, comparisons, levels


def quantum_markdown(index, nodes):
    def link(name):
        path = nodes[name]["module"].replace(".", "/") + ".lean"
        return f"[`{name.rsplit('.', 1)[-1]}`](../{path}#L{nodes[name]['line']})"

    lines = ["# Quantum information statement index", "",
             "This index links each scope to its independent Lean proof and the library",
             "results used in the proof. See [signature levels](README.md#signature-levels)",
             "for the coordinate checks. Edit [quantum.json](quantum.json) and",
             "[regenerate the index](README.md#quantum-information).", ""]
    for _, row in quantum_claims(index):
        if row["status"] != "corrected":
            lines.extend([f"## {row['title']}", "", row["convention"], ""])
        lines.extend([f"**{row['status']}** — {row['scope']}", ""])
        if "gap" in row:
            lines.extend([f"**Open scope** — {row['gap']}", ""])
        if "statement" in row:
            statement = nodes[row["statement"]]
            require(statement["kind"] == "definition" and statement["module"].startswith("audit."),
                    f"{row['statement']}: expected an independent audit proposition")
            lines.append(f"- Statement ({row['level']}) " + link(row["statement"]))
        lines.append(f"- Proof ({row['level']}) " + link(row["witness"]))
        for name, level in row["library"].items():
            lines.append(f"- Library ({level}) " + link(name))
        lines.append("")
    return "\n".join(lines)


def extract(directory, roots, claims, comparisons, levels):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(directory), env["LEAN_PATH"]])
    env["FQFP_AUDIT_DIR"] = str(directory)
    (directory / "roots.txt").write_text("\n".join(sorted(roots)), encoding="utf-8")
    physical = sorted(name for name, level in levels.items() if level == "physical")
    (directory / "physical.txt").write_text("\n".join(physical), encoding="utf-8")
    checks = list(comparisons)
    for claim in claims.values():
        if claim["relation"] in {"exact", "reverse"}:
            checks.append(f"{claim['relation']} {claim['witness']} {claim['library']}")
        elif claim["relation"] == "equivalent":
            checks.append(f"iff {claim['iff']} {claim['witness']} {claim['library']}")
        for item in claim.get("improvements", []):
            if item["kind"] == "constant":
                checks.append(f"constant {item['witness']}")
    (directory / "comparisons.txt").write_text("\n".join(checks), encoding="utf-8")
    # Compile the integrity script once here so Verify can call the same Lean signature
    # checker in the environment containing the independent audit statements.
    scripts = [ROOT / "scripts/AxiomBatch.lean", ROOT / "scripts/Integrity.lean"]
    for source in [*scripts, *sorted(AUDIT.rglob("*.lean"))]:
        path = source.relative_to(ROOT)
        target = directory / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([*LEAN, "-o", target, path], cwd=ROOT, env=env, check=True)
    subprocess.run([*LEAN, "tools/trotterzoo/Verify.lean"], cwd=ROOT, env=env, check=True)
    with (directory / "graph.jsonl").open(encoding="utf-8") as lines:
        return {node.pop("name"): node for node in map(json.loads, lines)}


def reachable(nodes, roots, *, include_types=False):
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            if include_types:
                pending.extend(nodes[name]["valueDeps"])
                pending.extend(nodes[name]["typeDeps"])
            else:
                pending.extend(nodes[name]["proofDeps"])
    return seen


def check_claims(nodes, claims):
    for key, claim in claims.items():
        relation = claim["relation"]
        require(relation in {"exact", "equivalent", "implies", "reverse", "review"},
                f"{key}: unknown statement relation")
        require(claim["scope"].strip(), f"{key}: missing scope")
        if claim.get("improvements"):
            require(relation == "implies", f"{key}: strengthening needs a proof of coverage")
            for item in claim["improvements"]:
                require(item["kind"] in SUFFIX and item["description"].strip()
                        and item["witness"] == claim["witness"] + "_" + SUFFIX[item["kind"]],
                        f"{key}: supply separate evidence for the improvement")
        if relation == "review":
            continue
        for name in evidence_names(claim):
            node = nodes[name]
            require(node["kind"] == "theorem" and node["module"].startswith("audit."),
                    f"{key}: missing independent proof {name}")
        library = nodes[claim["library"]]
        require(library["kind"] == "theorem" and library["module"].startswith("FQFP."),
                f"{key}: the library result must be an FQFP theorem")
        # A mention in the statement, an import or a structure field is insufficient.
        if relation in {"exact", "equivalent", "implies"}:
            seen = reachable(nodes, [claim["witness"]])
            require(claim["library"] in seen,
                    f"{key}: proof does not use {claim['library']}")
            if relation == "equivalent":
                require(claim["iff"] in seen, f"{key}: proof does not use the equivalence")


def read_catalog(site):
    catalog = json.loads((site / "catalog.json").read_text(encoding="utf-8"))
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(catalog["commit"] == revision, "Select the FQFP HEAD in catalog.json before refreshing")
    changes = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=all", "--",
         "FQFP", "FQFP.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"], cwd=ROOT)
    require(not changes, "Cannot pin a modified FQFP library to a Git commit")
    return catalog


def refresh(site, catalog, entries, nodes, roots, claims):
    # Keep the exported graph restricted to the site's own roots.
    nodes = {name: nodes[name] for name in reachable(nodes, roots, include_types=True)}
    for node in nodes.values():
        node.pop("proofDeps")
    for name in nodes.keys() - roots:
        for field in ("signature", "axioms", "line"):
            nodes[name].pop(field, None)
    revision = catalog["commit"]
    for entry in entries:
        node = nodes[entry["name"]]
        path = node["module"].replace(".", "/") + ".lean"
        require(path.startswith("FQFP/"), f"Unexpected library module {path}")
        line = (ROOT / path).read_text(encoding="utf-8").splitlines()[node["line"] - 1]
        require(entry["name"].split(".")[-1] in line, f"Source mismatch for {entry['name']}")
        entry.update(path=path, line=node["line"])
    proof = [f"FQFP Git commit {revision}"]
    for name in sorted(roots):
        node = nodes[name]
        proof.append(node.pop("signature"))
        axioms = node.pop("axioms")
        message = (f"depends on axioms: [{', '.join(axioms)}]" if axioms
                   else "does not depend on any axioms")
        proof.append(f"'{name}' {message}")

    files = {"proof-audit.txt": "\n".join(proof) + "\n",
             "catalog.json": json.dumps(catalog, indent=2, ensure_ascii=False) + "\n"}
    sources = {"audit/claims.json"}
    for claim in claims.values():
        for name in evidence_names(claim):
            sources.add(nodes[name]["module"].replace(".", "/") + ".lean")
    for source in sorted(sources):
        files[source] = (ROOT / source).read_text(encoding="utf-8")
    digests = {key: hashlib.sha256(text.encode()).hexdigest() for key, text in files.items()}
    graph = {"commit": revision, "sha256": digests, "nodes": nodes}
    files["dependencies.json"] = json.dumps(graph, ensure_ascii=False, sort_keys=True,
                                            separators=(",", ":")) + "\n"
    for name, text in files.items():
        path = site / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode())


def run_audits(directory, site=None, *, write_index=False):
    """Keep the compiled audit modules available for optional kernel replay."""
    claims = json.loads((AUDIT / "claims.json").read_text(encoding="utf-8"),
                        object_pairs_hook=unique_fields)
    require(isinstance(claims, dict) and claims, "Empty or invalid paper index")
    witnesses = {name for claim in claims.values() for name in evidence_names(claim)}
    roots = witnesses | {claim["library"] for claim in claims.values() if "library" in claim}
    if site:
        catalog = read_catalog(site)
        entries = [e for row in catalog["results"] + catalog["issues"]
                   for e in row["lean"] if not e.get("worktree")]
        roots.update(e["name"] for e in entries)
    index = json.loads((AUDIT / "quantum.json").read_text(encoding="utf-8"),
                       object_pairs_hook=unique_fields)
    quantum, comparisons, levels = quantum_evidence(index)
    indexed = {row["witness"] for row in quantum.values()}
    nodes = extract(directory, roots | levels.keys(), claims, comparisons, levels)
    targets = json.loads((directory / "theorems.json").read_text(encoding="utf-8"))
    check_registration(targets, witnesses, indexed)
    check_claims(nodes, claims)
    check_claims(nodes, quantum)
    path = AUDIT / "quantum.md"
    markdown = quantum_markdown(index, nodes)
    if write_index:
        path.write_bytes(markdown.encode("utf-8"))
    else:
        require(path.is_file() and path.read_text(encoding="utf-8") == markdown,
                "Stale quantum index. Run lake env python tools/trotterzoo/check.py --write-index")
    if site:
        refresh(site, catalog, entries, nodes, roots, claims)
    return targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, help="refresh evidence in a TrotterZoo checkout")
    parser.add_argument("--write-index", action="store_true", help="regenerate audit/quantum.md")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run_audits(Path(directory), args.site, write_index=args.write_index)


if __name__ == "__main__":
    main()
