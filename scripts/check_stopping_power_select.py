"""Audit SELECT schedules and CSA resource inputs against the pinned source.

Usage: python scripts/check_stopping_power_select.py path/to/upstream
This checks transcription and source allocation, not FQFP native quantum correctness.
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
"""

import argparse
from pathlib import Path
import re
import subprocess

from check_stopping_power_source import COMMIT, SOURCE, read


def declaration(text, name):
    start = re.search(r"^(?:noncomputable )?def " + re.escape(name) + r"\b", text, re.M)
    if start is None:
        raise ValueError(f"Missing declaration {name}")
    tail = text[start.end():]
    end = re.search(r"^(/--|theorem |(?:noncomputable )?def |attribute |end )", tail, re.M)
    return tail[:end.start()] if end else tail


def source_vector(text, name):
    return re.findall(r"=>\s*(\d+|\.t\d+_\d+)", declaration(text, name))


def local_vector(text, name):
    body = declaration(text, name)
    return re.findall(r"\d+", body.split("![", 1)[1].split("]", 1)[0])


def check_equal(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected}, found {actual}")


def stream_batches(text, tier):
    body = declaration(text, f"dCleanHybridStreamAdd218_{tier}")
    specs = {name: tuple(map(int, params.split())) for name, params in re.findall(
        r"def (wcsa\d+Spec) : WeightedCsa3GenSpec ((?:\d+ ){4}\d+) where", text)}
    batches = re.findall(r"d(Step1XorK|WeightedModAdd) v (wcsa\d+Spec).*?"
                         r"rSum14\.slice (\d+) (\d+)", body, re.S)
    expected_count = {128: 12, 146: 11}[tier]
    check_equal(len(batches), expected_count, f"{tier}-wire batch count")
    prices = []
    for kind, name, offset, width in batches:
        inputs0, inputs1, inputs2, bits, carries = specs[name]
        width = int(width)
        # The source first batch XORs into a clean slice; subsequent batches add modulo 2^W.
        and_bound = carries if kind == "Step1XorK" else carries + width - 1
        prices.append(4 * and_bound)
    return prices


def temporary_and_gates(source, local):
    """Compare native instructions, expanding each source inverse T as T; S; Z."""
    wires = {"control₁": 0, "control₂": 1, "ancilla": 2}
    for upstream, target in [("andCompute", "computeGates"),
                             ("andUncomputeFixup", "fixupGates")]:
        expected = []
        for step in declaration(source, upstream).split(";;ᶜ"):
            match = re.search(r"Circuit\.(H|T|S|X|CNOT)\s+(\w+)(?:\s+(\w+))?", step)
            if match is None:
                raise ValueError(f"Unrecognized {upstream} source step: {step}")
            gate, first, second = match.groups()
            operands = (wires[first], wires[second]) if gate == "CNOT" else (wires[first],)
            expected.append((gate.lower(), *operands))
            if ".inverse" in step:
                check_equal(gate, "T", "temporary-AND inverse gate")
                expected.extend([("s", *operands), ("z", *operands)])
        actual = []
        for match in re.finditer(r"\.onWire \.(\w+) (\d+)|"
                                 r"⟨\.cnot, pairWires (\d+) (\d+)", declaration(local, target)):
            gate, wire, control, target_wire = match.groups()
            actual.append((gate, int(wire)) if gate else
                          ("cnot", int(control), int(target_wire)))
        check_equal(actual, expected, target)
    print("native temporary-AND compute and fixup instructions match the pinned source")


def in_place_adder_gates(source, local):
    """Check the five source CNOTs, the AND operands and the compute/erase nesting."""
    body = declaration(source, "withInPlaceFullAdd").split("@[simp]", 1)[0]
    wires = {"a": 0, "b": 1, "c": 2, "coutWire": 3}
    expected = [(wires[c], wires[t]) for c, t in
                re.findall(r"\.cnot (\w+) (\w+) ", body)]
    actual = []
    for name in ["preGates", "postGates"]:
        actual.extend((int(c), int(t)) for c, t in
                      re.findall(r"⟨\.cnot, pairWires (\d+) (\d+)", declaration(local, name)))
    check_equal(expected, [(0, 1), (0, 2), (0, 3), (0, 2), (2, 1)],
                "source full-adder CNOT layout")
    check_equal(actual, expected, "native full-adder CNOT layout")
    for fragment in ["withCliffAlloc cPre", "withTempBit b c coutWire",
                     "withCliffAlloc cInner body"]:
        if fragment not in body:
            raise ValueError(f"Source full-adder nesting changed: {fragment}")
    expected_compute = """preGates ++
        TemporaryAnd.computeGates.map (Instruction.reindex (Fin.succEmb 3)) ++ postGates"""
    expected_erase = """.seq (.ofList (inverseBlock postGates ++ readoutGates))
        (.seq (.measure carryWire (.measure _))
          (.seq (.ite (fun s => s == 1) (.ofList fixupGates) .skip)
            (.ofList (inverseBlock preGates))))"""
    for name, expected_body in [("computeGates", expected_compute), ("uncompute", expected_erase),
                               ("carryWire", "TemporaryAnd.targetWire.trans (Fin.succEmb 3)"),
                               ("readoutGates", """[.onWire .h (2 : Fin 3)].map
                                (Instruction.reindex (Fin.succEmb 3))"""),
                               ("fixupGates", """TemporaryAnd.fixupGates.map
                                (Instruction.reindex (Fin.succEmb 3))""")]:
        actual_body = declaration(local, name).split(":=", 1)[1]
        check_equal("".join(actual_body.split()), "".join(expected_body.split()), name)
    print("native one-clean-carry full-adder layout and nesting match the pinned source")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    sha = subprocess.check_output(
        ["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    check_equal(sha, COMMIT, "upstream commit")
    names = ["Bell18StageABrg", "HybridStream168", "StageBOneWireOpen", "CanonQftHad128",
             "FusedSlot4Slot0", "XorForestStageA128", "Slot1Pwu24Stitch", "AsymTwistShell",
             "WideTwist54Bridge", "Slot3BoothPartner", "SharedBank114Tw", "Slot2ZeroMux28To35"]
    paths = [f"{SOURCE}/{name}.lean" for name in names]
    paths.append("QuantumComputationDiscoveries/Algorithms/StoppingPower.lean")
    primitive_paths = ["QuantumComputation/Circuits/Toffoli.lean",
                       "QuantumComputation/Circuits/Gates.lean",
                       f"{SOURCE}/CleanAncillaComb.lean"]
    dirty = subprocess.check_output(
        ["git", "-C", str(args.upstream), "status", "--porcelain", "--",
         *paths, *primitive_paths],
        text=True).strip()
    if dirty:
        raise ValueError("Pinned upstream audit sources have local modifications")
    texts = {name: read(args.upstream / path) for name, path in zip(names, paths)}
    live = read(args.upstream / paths[-1])
    local_dir = Path(__file__).resolve().parents[1] / "FQFP/QuantumProgram/Examples/StoppingPower"
    audit = read(local_dir / "SelectResources.lean")
    plan = read(local_dir / "StreamSchedule.lean")
    native_and = read(local_dir / "TemporaryAnd.lean")
    native_adder = read(local_dir / "InPlaceAdder.lean")
    for name in [audit, plan, native_and, native_adder]:
        if COMMIT not in name:
            raise ValueError("Missing local provenance pin")
    temporary_and_gates(read(args.upstream / primitive_paths[0]), native_and)
    in_place_adder_gates(read(args.upstream / primitive_paths[2]), native_adder)
    for source, target in [("coBSched", "widthB"), ("coWSched", "widthW"),
                           ("coBSubSched", "widthSub"), ("coBkSched", "widthKick")]:
        check_equal(local_vector(audit, target), source_vector(live, source), target)
    cores = dict(re.findall(r"\| (\.t\d+_\d+) => (\d+)",
                            declaration(texts["CanonQftHad128"], "Norm1sTier.tCoreWide")))
    tiers = source_vector(live, "coTierSched")
    check_equal(local_vector(audit, "normCore"), [cores[t] for t in tiers], "normCore")
    savings = {"18": "76", "17": "64", "16": "44"}
    check_equal(local_vector(audit, "normSaving"), [savings[t.split("_")[1]] for t in tiers],
                "normSaving")
    bell = texts["Bell18StageABrg"]
    for direction in ["Add", "Inv"]:
        wrapper = declaration(bell, f"dStr{direction}218_3AxisBorrow_auto")
        if f"dStr{direction}218_3AxisBorrow_136" not in wrapper:
            raise ValueError("Upstream auto dispatcher changed")
        fixed = declaration(bell, f"dStr{direction}218_3AxisBorrow_136")
        if "axSpec218_164 axSpec218_146 axSpec218_128" not in fixed:
            raise ValueError("Upstream baseline tiers changed")
    # Audit the three source certificates as data, and recompute the two affected batch prices.
    source_prices = dict(re.findall(r"def axSpec218_(\d+) : AxisStreamSpecOf slot2AxisSum"
                                   r" (?:\d+) (\d+) where", bell))
    local_prices = dict(re.findall(r"\| \.work(\d+) => (\d+)",
                                  declaration(plan, "Variant.tBound")))
    check_equal(local_prices, source_prices, "axis T certificate prices")
    for tier in [128, 146]:
        prices = stream_batches(bell, tier)
        check_equal(sum(prices), int(source_prices[str(tier)]), f"tier {tier} batch T sum")
        print(f"axis {tier}: {len(prices)} batches, T bound {sum(prices)}, batch bounds {prices}")
    if "QRegister ((mWorkSub18 - 36) + kIdle)" not in bell:
        raise ValueError("Stream workspace allocation changed")
    folded = declaration(texts["StageBOneWireOpen"],
                         "foldedCircuitSpec_Bell18OpenQft_OneWire_mWork_ofStageA")
    if "(mWork - 18) - 18" not in folded:
        raise ValueError("Folded SELECT workspace allocation changed")
    work = (210 - 18 - 18 - 36) + 11
    check_equal(work, 149, "endpoint stream workspace")
    print("pinned SELECT schedules, source tiers, batch prices and workspace checks passed")
    print("candidate endpoint tiers: 164 / 146 / 146; pair bound 31248 -> 31240")
    print("Full stream-backend equivalence remains unproved; no endpoint native saving certified")


if __name__ == "__main__":
    main()
