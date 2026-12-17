"""Check the paper statements. Optionally refresh a separate TrotterZoo checkout.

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


def extract(directory, roots, claims):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(directory), env["LEAN_PATH"]])
    env["FQFP_AUDIT_DIR"] = str(directory)
    (directory / "roots.txt").write_text("\n".join(sorted(roots)), encoding="utf-8")
    checks = []
    for claim in claims.values():
        if claim["relation"] in {"exact", "reverse"}:
            checks.append(f"{claim['relation']} {claim['witness']} {claim['library']}")
        elif claim["relation"] == "equivalent":
            checks.append(f"iff {claim['iff']} {claim['witness']} {claim['library']}")
        for item in claim.get("improvements", []):
            if item["kind"] == "constant":
                checks.append(f"constant {item['witness']}")
    (directory / "comparisons.txt").write_text("\n".join(checks), encoding="utf-8")
    for source in sorted(AUDIT.rglob("*.lean")):
        path = source.relative_to(ROOT)
        target = directory / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([*LEAN, "-o", target, path], cwd=ROOT, env=env, check=True)
    subprocess.run([*LEAN, "tools/trotterzoo/Verify.lean"], cwd=ROOT, env=env, check=True)
    with (directory / "graph.jsonl").open(encoding="utf-8") as lines:
        return {node.pop("name"): node for node in map(json.loads, lines)}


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
            seen = set()
            pending = [claim["witness"]]
            while pending:
                name = pending.pop()
                if name not in seen:
                    seen.add(name)
                    pending.extend(nodes[name]["valueDeps"])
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


def run_audits(directory, site=None):
    """Keep the compiled audit modules available for optional kernel replay."""
    claims = json.loads((AUDIT / "claims.json").read_text(encoding="utf-8"))
    witnesses = {name for claim in claims.values() for name in evidence_names(claim)}
    roots = witnesses | {claim["library"] for claim in claims.values() if "library" in claim}
    if site:
        catalog = read_catalog(site)
        entries = [e for row in catalog["results"] + catalog["issues"]
                   for e in row["lean"] if not e.get("worktree")]
        roots.update(e["name"] for e in entries)
    nodes = extract(directory, roots, claims)
    check_claims(nodes, claims)
    targets = json.loads((directory / "theorems.json").read_text(encoding="utf-8"))
    missing = witnesses - {name for _, name in targets}
    require(not missing, f"Unregistered audit theorems: {missing}")
    if site:
        refresh(site, catalog, entries, nodes, roots, claims)
    return targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, help="refresh evidence in a TrotterZoo checkout")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run_audits(Path(directory), args.site)


if __name__ == "__main__":
    main()
