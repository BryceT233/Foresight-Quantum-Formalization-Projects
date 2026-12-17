"""Replay statement audits for a paper release, using the project's Lean toolchain.

Run from FQFP with lake env python -m tools.kernel.check OUTPUT.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

from tools.trotterzoo.check import ROOT, require, run_audits

AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
EXPORT = "proofs.ndjson"


def write_json(path, data):
    path.write_bytes((json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, encoding="utf-8").strip()


def binary(prefix, name):
    path = prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
    require(path.is_file(), f"Missing {path}")
    return path


def checker_env(exe):
    # In particular the second checker must not load the first toolchain's shared libraries.
    env = os.environ.copy()
    for key in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "LEAN_SYSROOT", "LEAN_PATH"):
        env.pop(key, None)
    env["PATH"] = str(exe.parent) + os.pathsep + env["PATH"]
    return env


def version(exe, flag="--version"):
    return subprocess.check_output([exe, flag], env=checker_env(exe),
                                   encoding="utf-8").splitlines()[0]


def index_export(path, roots):
    """Read the actual exported declarations, including all parts of mutual inductives."""
    names = {0: ""}
    declarations = {}
    axioms = []

    def record(kind, item):
        name = names[item["name"]]
        require(name not in declarations, f"Duplicate declaration {name}")
        require(not item.get("isUnsafe") and item.get("safety", "safe") == "safe",
                f"Unsafe or partial declaration {name}")
        if kind == "axiom":
            require(name in AXIOMS, f"Unexpected axiom {name}")
            axioms.append(name)
        declarations[name] = kind

    with path.open("rb") as stream:
        meta = json.loads(next(stream))["meta"]
        require(meta["format"]["version"] == "3.1.0", "Review the new export format")
        for line in stream:
            # Expression and universe entries dominate a large export. Both checkers
            # read them in full. Here we only need names and declaration records.
            if b'"ie":' in line or b'"il":' in line:
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str") or row["num"]
                prefix = names[part["pre"]]
                leaf = part["str"] if "str" in part else str(part["i"])
                if "." in leaf or ("str" in part and leaf.isdecimal()):
                    leaf = f"«{leaf}»"
                names[row["in"]] = f"{prefix}.{leaf}" if prefix else leaf
            elif "inductive" in row:
                for key, kind in [("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")]:
                    for item in row["inductive"][key]:
                        record(kind, item)
            else:
                (kind,) = row
                require(kind in {"def", "thm", "axiom", "quot", "opaque"}, f"Unknown {kind}")
                record(kind, row[kind])
    require(roots, "Empty selection")
    for name in roots:
        require(declarations.get(name) == "thm", f"Missing theorem {name} in export")
    return meta, declarations, sorted(axioms)


def export(exporter, target, modules, roots, directory):
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=str(directory) + os.pathsep + os.environ["LEAN_PATH"])
    with target.open("wb") as stream:
        subprocess.run([exporter, *modules, "--", *roots], cwd=ROOT, env=env, stdout=stream,
                       check=True)


def check(directory, kernels, count, negative=False):
    """Require the expected checker verdict. A crash or parse error is not a rejection."""
    write_json(directory / "nanoda.json", {
        "export_file_path": EXPORT, "num_threads": 4, "stack_size_bytes": 128 * 1024**2,
        "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_to_stdout": True, "pp_declars": [], "print_success_message": True,
    })
    for name, exe in kernels.items():
        nanoda = name == "nanoda"
        args = ["nanoda.json"] if nanoda else ["--from-export", EXPORT]
        print(f"{name}: {'invalid proof' if negative else f'{count} declarations'}", flush=True)
        result = subprocess.run([exe, *args], cwd=directory, env=checker_env(exe),
                                stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        log = result.stdout.strip()
        (directory / f"{name}.log").write_text(log + "\n", encoding="utf-8")
        if negative and nanoda:
            ok = result.returncode == 101 and "assertion failed: self.def_eq(u, v)" in log
        elif negative:
            ok = (result.returncode == 1 and "rejects the solution" in log
                  and "declaration type mismatch, 'trivial'" in log)
        else:
            expected = (f"Checked {count} declarations with no errors" if nanoda
                        else "Lean default kernel accepts the solution")
            ok = result.returncode == 0 and log.splitlines()[-1:] == [expected]
        require(ok, f"Unexpected {name} result (exit {result.returncode}):\n{log}")


def controls(directory, exporter, kernels):
    good = directory / "valid"
    bad = directory / "invalid"
    good.mkdir()
    bad.mkdir()
    export(exporter, good / EXPORT, ["Init"], ["trivial"], good)
    _, decls, _ = index_export(good / EXPORT, ["trivial"])
    check(good, kernels, len(decls))
    # Preserve the type and every dependency. Substitute True for its proof True.intro.
    lines = (good / EXPORT).read_bytes().splitlines(keepends=True)
    row = json.loads(lines[-1])
    require(row["thm"]["value"] != row["thm"]["type"], "Invalid positive control")
    row["thm"]["value"] = row["thm"]["type"]
    (bad / EXPORT).write_bytes(b"".join(lines[:-1]) + json.dumps(row).encode() + b"\n")
    check(bad, kernels, len(decls), negative=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the proof bundle")
    parser.add_argument("--audit", action="append",
                        help="e.g. ProductFormula (repeatable, default all)")
    parser.add_argument("--also-lean", type=Path, help="additional Lean installation prefix")
    parser.add_argument("--draft", action="store_true", help="allow uncommitted inputs for testing")
    args = parser.parse_args()
    require(Path.cwd() == ROOT and os.environ.get("LEAN_PATH"),
            "Run lake env python -m tools.kernel.check from the project root")
    revision = output("git", "rev-parse", "HEAD")
    if not args.draft:
        require(not output("git", "status", "--porcelain"), "Commit changes or use --draft")
    out = args.output.resolve()
    out.mkdir(parents=True)
    prefix = Path(output("lean", "--print-prefix"))
    exporter = binary(prefix, "leanexport")
    kernels = {"lean": binary(prefix, "leanchecker"), "nanoda": binary(prefix, "nanoda_bin")}
    versions = {"lean": version(binary(prefix, "lean")),
                "nanoda": version(kernels["nanoda"], "--help")}
    if args.also_lean:
        other = args.also_lean.resolve()
        versions["other"] = version(binary(other, "lean"))
        require(versions["other"] != versions["lean"], "Select a different Lean version")
        kernels["other"] = binary(other, "leanchecker")
    controls(out, exporter, kernels)
    subprocess.run(["lake", "build", "FQFP"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        targets = run_audits(directory)
        modules = {module for module, _ in targets}
        if args.audit:
            selected = {"audit." + name for name in args.audit}
            require(selected <= modules, f"Unknown audit modules {selected - modules}")
            modules = selected
        roots = {name: module for module, name in sorted(targets) if module in modules}
        require(roots, "No audit theorems selected")
        print(f"Exporting {len(roots)} theorems from {sorted(modules)}", flush=True)
        export(exporter, out / EXPORT, sorted(modules), sorted(roots), directory)
    sha = digest(out / EXPORT)
    meta, decls, axioms = index_export(out / EXPORT, roots)
    commit = meta["lean"]["githash"]
    require(re.fullmatch(r"[0-9a-f]{40}", commit) and f"commit {commit}," in versions["lean"],
            "Exporter and Lean revisions differ")
    write_json(out / "declarations.json", decls)
    check(out, kernels, len(decls))
    require(digest(out / EXPORT) == sha, "Proof export changed during replay")
    if not args.draft:
        require(revision == output("git", "rev-parse", "HEAD") and
                not output("git", "status", "--porcelain"), "Release checkout changed")
    files = sorted(p for p in out.rglob("*") if p.is_file())
    write_json(out / "report.json", {
        "draft": args.draft, "baseCommit": revision, "toolchain": versions, "export": meta,
        "platform": platform.platform(), "roots": roots, "declarations": len(decls),
        "axioms": axioms, "accepted": list(kernels), "rejectedInvalidProof": list(kernels),
        "binaries": {name: digest(path) for name, path in {**kernels, "leanexport": exporter}.items()},
        "sha256": {p.relative_to(out).as_posix(): digest(p) for p in files},
    })
    print(f"Verified {len(roots)} theorems and their dependencies. Report: {out / 'report.json'}")


if __name__ == "__main__":
    main()
