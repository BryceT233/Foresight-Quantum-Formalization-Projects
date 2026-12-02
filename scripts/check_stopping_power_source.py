"""Check the maintained Lean tables against a local checkout of the pinned upstream.

Usage: python scripts/check_stopping_power_source.py path/to/formal-quantum-computation
This is a provenance/transcription check; Lean proves semantic preservation and resource counts.
No network access or upstream build is required.

Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
"""

import argparse
from pathlib import Path
import re
import subprocess


COMMIT = "a88de8ff65d78af564b2373088ca369dc95f6547"
SOURCE = "QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution"


def read(path):
    return path.read_text(encoding="utf-8")


def tokens(value):
    return re.findall(r"\d+|true|false", value)


def definition(text, name):
    match = re.search(r"\bdef " + re.escape(name) + r"\b[^:]*:.*?:=\s*(.*?)"
                      r"(?=\n(?:@\[|theorem |def |noncomputable |/--))", text, re.S)
    if not match:
        raise ValueError(f"Missing source definition: {name}")
    return match.group(1).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    sha = subprocess.check_output(
        ["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    if sha != COMMIT:
        raise ValueError(f"Expected pinned commit {COMMIT}, found {sha}")
    # A dirty checkout would invalidate a commit-only provenance check.
    paths = [f"{SOURCE}/PosPrep80BhmtCert.lean", f"{SOURCE}/PosPrep80VepCore.lean"]
    dirty = subprocess.check_output(
        ["git", "-C", str(args.upstream), "status", "--porcelain", "--", *paths],
        text=True).strip()
    if dirty:
        raise ValueError("Pinned upstream source files have local modifications")
    live = read(args.upstream / paths[0])
    old = read(args.upstream / paths[1])
    local = read(Path(__file__).resolve().parents[1] /
                 "FQFP/QuantumProgram/Examples/StoppingPower/Data.lean")
    if COMMIT not in local:
        raise ValueError("Local data header does not pin the expected commit")

    table = local.split("def rotationTable", 1)[1].split("def layerCount", 1)[0]
    entries = re.findall(r"\| (?:⟨(\d+), _⟩|(_)) =>\s*(⟨.*?⟩)", table, re.S)
    actual = {int(i) if i else 37: tokens(value) for i, _, value in entries}
    expected = {i: tokens(definition(live, f"telePoolSpec_{i + 2}")) for i in range(38)}
    if actual != expected:
        raise ValueError("Rotation table differs from the production synthesis words/masks")

    branches = local.split("def branchTable", 1)[1].split("def flipTable", 1)[0]
    branch_rows = re.findall(r"\| (\d) =>\s*\[(.*?)\]", branches, re.S)
    for i, row in branch_rows:
        actual_pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", row)]
        source_row = definition(live, f"hsBranchesIdx_{i}")
        expected_pairs = [(int(a), int(b) - 2) for a, b in re.findall(
            r"⟨(\d+),\s*by\s+decide⟩,\s*telePoolSpec_(\d+)", source_row)]
        if actual_pairs != expected_pairs:
            raise ValueError(f"Control/pool mapping differs for split {i}")
    if len(branch_rows) != 6:
        raise ValueError("Expected six production branch tables")

    layers = re.search(r"def layerCount.*?:= !\[(.*?)\]", local).group(1)
    expected_layers = [re.search(r"cTeleMux (\d+)", definition(live, f"cHsSplit_{i}")).group(1)
                       for i in range(6)]
    if tokens(layers) != expected_layers:
        raise ValueError("Layer counts differ from the live endpoint")
    flips = local.split("def flipTable", 1)[1]
    flip_rows = re.findall(r"\| (\d) =>\s*\[(.*?)\]", flips, re.S)
    if len(flip_rows) != 6:
        raise ValueError("Expected six final-flip tables")
    for i, row in flip_rows:
        expected_flips = re.findall(r"⟨(\d+),", definition(old, f"hsFlipsIdx_{i}"))
        if tokens(row) != expected_flips:
            raise ValueError(f"Final flip differs for split {i}")
    print(f"Verified {COMMIT}: 38 rotation specs, six branch tables, layer counts and final flips.")


if __name__ == "__main__":
    main()
