# Shor circuit certificates

## Current baseline

The default is [Track B](baseline-1537.qasm) for N = 1537 and a = 2.
From the FQFP root, after building the library, run

```sh
python tools/shor/baseline.py
```

This checks the OpenQASM 3 source digest, validates the host feedback, compares
the normalized operations and scores against [baseline.json](baseline.json),
checks the [generated gate table](../../FQFP/QuantumProgram/Examples/Shor/BaselineData.lean),
then builds the library including the [Lean certificate](../../FQFP/QuantumProgram/Examples/Shor/Baseline.lean).
Pass `--export` to regenerate both the JSON report and the Lean table from the pinned QASM.
The certificate imports the table as a Lean module so changes invalidate its build.
CI uses `--check-only` before the normal library build to detect stale generated files.
The source is a byte-for-byte copy of the local export
`RSA_Shor_autooptimization_best/circuits_N1537_a2/circuits/shor_11bit_N1537_a2_measured_uncompute_D1217.qasm`.
This file was untracked in the source checkout. Its SHA-256 identifies the export
independently of the compiler commit.

| Rounds | Declared wires | Used wires | Worst-case CX | CX depth | Ancilla measurements |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 31 | 30 | 3419 | 1217 | 514 |

Each RCCX contributes three CX gates. All 470 conditional CZ gates count as one CX
each in the worst case. The expected count is 3184 for unbiased measurement outcomes.
The depth calculation includes dependencies on measurements and synchronizes the
control between rounds. Single-qubit operations and classical processing take zero time.

The normalized gate lists use operand counts 1, 2 and 3 for X, CX and RCCX.
Reserved leading tags 31 and 32 denote measurement in the X basis followed by
reset and conditional correction. Tag 31 carries the measured wire and a list of
Z targets. Tag 32 carries the measured wire and two CZ operands. The kernel requires
a zero RCCX target and checks that the measured bit equals the parity or product
that determines the correction on each lane. It checks the complete packed output
against modular arithmetic on both controls, starting at residue one in round zero
and on all 1537 residues thereafter. The handoffs use the Gray encoding of x or −x.

The Lean statements cover the normalized macro model and the worst-case CX count.
The QASM parser, the matrix interpretation of the macros, the depth score and the
semiclassical measurement loop are outside those statements.

## Small reversible examples

Two independent examples for N = 15 exercise the reversible X, CNOT and CSWAP
checkers. These use plain binary and do not require measurement corrections.

```sh
lake env lean --run tools/shor/CheckFirstRound.lean tools/shor/first-round-15.json
lake env lean --run tools/shor/CheckDoubling.lean tools/shor/doubling-15.json
```

The two-round preparation example maps one to four when enabled. The separate
doubling example checks 82 gates on 30 inputs. `CycleSlice.checkDoubling_superposition`
lifts the accepted doubling slice to the unitary on the clean input subspace.
For local [regression tests](../../README.md#checks), useful negative cases include
reordered gates, incorrect operands, dirty scratch and mismatched measurement corrections.

[export_first_round.py](export_first_round.py) can export compatible reversible
cycle witnesses from a validated compiler object. Use the evaluator's isolated
compiler environment on macOS or Linux.
