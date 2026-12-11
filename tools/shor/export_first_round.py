"""Export a Shor cycle witness from the evaluator's validated circuit object.

Run with the RSA_Shor_autooptimization environment (macOS or Linux):
    python export_first_round.py --compiler workspace/compiler.py --N 1159 --a 2 --out round.json

The evaluator owns candidate execution and isolation. The Lean checker consumes only JSON.
"""

import argparse
from dataclasses import asdict
import json
from pathlib import Path


def cycle_slice(circuit, index):
    """Project one complete cycle with its original index and the full circuit header."""
    if not 0 <= index < len(circuit.cycles):
        raise ValueError(f"cycle index {index} outside circuit with {len(circuit.cycles)} cycles")
    return {
        "N": circuit.N,
        "a": circuit.a,
        "n_work": circuit.n_work,
        "num_qubits": circuit.num_qubits,
        "ctrl_qubit": circuit.ctrl_qubit,
        "work_qubits": circuit.work_qubits,
        "m": len(circuit.cycles),
        "cycle": asdict(circuit.cycles[index]),
    }


def first_round(circuit):
    """Project cycle zero for the state-preparation checker."""
    return cycle_slice(circuit, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--N", required=True, type=int)
    parser.add_argument("--a", default=2, type=int)
    parser.add_argument("--cycle-index", type=int, default=0)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()

    from evaluator.isolation import compile_isolated

    circuit, _ = compile_isolated(args.compiler, args.N, args.a)
    try:
        witness = cycle_slice(circuit, args.cycle_index)
    except ValueError as exc:
        parser.error(str(exc))
    args.out.write_text(json.dumps(witness) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
