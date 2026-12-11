# Shor circuit certificates

From the FQFP root, check the exported first cycle with

```sh
lake build FQFP
lake env lean --run tools/shor/CheckFirstRound.lean tools/shor/first-round-1159.json
```

The example prints `PASS N=1159 a=2 m=14 A=118 CNOT=6`. Exit code 0 means the supplied
slice passed, 1 means a header or circuit mismatch, and 2 means invalid arguments or JSON.
The input to the mathematical statement is the supplied circuit header and its complete
first cycle. The checker recomputes the multiplier, checks the work-register layout, and
decodes every gate in order. It recognizes one CNOT on each changed bit, in any order.
Other implementations may realize the same unitary.

`FirstRound.check_gates` identifies the exact raw gates covered by a successful check.
`FirstRound.check_superposition` gives the operator action on an arbitrary control
superposition with the work register initialized to one. Each spectator basis word is
preserved. `controlledDouble_eq` in the sibling ModularDoubling module separately specifies
the modular reduction and flag cleanup at the arithmetic level.

## Export a compiler result

Use the Python environment of the installed RSA_Shor_autooptimization evaluator, on a host
supporting its isolated compiler. Set `FQFP_ROOT` to this checkout and run

```sh
python "$FQFP_ROOT/tools/shor/export_first_round.py" \
  --compiler /path/to/candidate/workspace/compiler.py --N 1159 --a 2 --out round.json
```

The exporter calls the evaluator's `compile_isolated` and projects the returned dataclass.
From within the trusted evaluator, `first_round(circuit)` makes the same projection of a
previously validated object.

## Reproducing the example

The included JSON was exported from `tests/fixtures/redteam/legal.py` at Shor revision
`63bf1b93e4d6f162d4614ae149e227f72c382e78`. To use the exporter command above, point
it at `workspace/compiler.py` of candidate `15f28ecb06f27c9fb82bdf659f593117af2f9752`,
which contains the same compiler source blob.

For a matched comparison we compiled the 14-cycle candidate, kept cycles 1 through 13,
and regenerated cycle zero with the reference `workspace.haner_baseline.c_mul_mod`.
Both runs used the original layout of 28 wires, the same base 2 and multiplier 118.
The figures below come from the Shor evaluator's `compute_metrics`.

| Implementation in cycle zero | First-cycle main gates | First-cycle depth | Total main gates | Total depth |
| --- | ---: | ---: | ---: | ---: |
| General controlled multiplication | 18,363 | 17,364 | 236,484 | 223,143 |
| Checked CNOT preparation | 6 | 6 | 218,127 | 205,785 |

The regression in `FQFPTest/Optimization.lean` checks this JSON, a permutation of its
gates, an empty identity preparation, and mutations of the opcode, wires, layout and
cycle metadata.

## Controlled modular doubling

Export cycle 13 of the same legal 11-bit compiler with `--cycle-index 13` added to the
exporter command above. Run the independent checker from FQFP with

```sh
lake env lean --run tools/shor/CheckDoubling.lean round.json
lake env lean --run tools/shor/CheckDoubling.lean tools/shor/doubling-15.json
```

The first command checks the supplied slice. For the 11-bit reference it reports
`PASS N=1159 cycle=13 gates=614 inputs=2318`. The bundled four-bit example reports
`PASS N=15 cycle=6 gates=82 inputs=30`. Both examples use the reference compiler identified
above. The checker verifies the independently computed round multiplier, decodes all X,
CNOT and CSWAP instructions, and evaluates each control branch on every residue below
the modulus. The comparison covers the entire physical output, including the control,
overflow, flag and scratch wires. Verification work scales with the product of the
modulus and the number of submitted gates.

`CycleSlice.checkDoubling_superposition` lifts an accepted slice to the exact unitary on
arbitrary superpositions with initially clean scratch. `doubling_of_stage_contracts`
also supports independent replacement of the shift, carry, conditional subtraction and
cleanup blocks. On the four-bit example their gate ranges in zero-based half-open
notation are [0,4), [4,51), [51,79) and [79,82). CI checks those four boundaries,
kernel-checks the whole example, accepts an extra cancelling pair, and rejects a
same-size mutation that redirects flag cleanup to another scratch wire. The certificate
covers the supplied gate list and legal input subspace. Runtime sampling and the Python
code generator across future inputs have separate validation requirements.
