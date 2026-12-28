# Statement audits

These files are clients of the library. Each names the assumptions and conclusion
being checked independently of the library proof. A failed application means that
particular proof term no longer fits. Review the mathematics before changing a
statement, its comparison or its status.

* [ProductFormula.lean](ProductFormula.lean) covers the two commutator error
  branches, the Suzuki coefficients and the refined finite-step estimate.
* [Simulation.lean](Simulation.lean) covers mixing, qDRIFT and projected error
  accumulation. It checks channel signs and normalization conventions.
* [Carleman.lean](Carleman.lean) separates a conditional vector estimate
  from two scalar models. In the damped case it checks the solution, the
  geometric error, the sufficient order for a given tolerance and the exact
  range of uniform convergence.
* [Measurement.lean](Measurement.lean) checks total variation with the half
  trace norm and retains a uniform comparison budget in a normalized limit.
  It checks that local Pauli readouts distinguish channels with two-qubit
  outputs on all pure inputs. It also checks that one family of 4^m pure inputs
  suffices for arbitrary m-to-n qubit channels with exact local readout.
  It checks that qudit evolution followed by compressed
  measurement reproduces the ambient distribution.
  It also checks the exact commuting cutoff formula and a single qudit
  approximation that works for every finite measurement of a normal state.
  The spectral simulation check uses one finite state and one family of
  evolutions for all times and measurements. The extension checks cover
  embedded qudits, positive retention and zero retention. For the oscillator,
  the thermal tail equals both the failure probability and the total variation
  distance from the finite simulation.
* [QuantumInformation.lean](QuantumInformation.lean) expands the two suprema
  in the product-state capacity theorem and checks achievability with the
  requested message counts and vanishing maximum error. It also checks the
  four-Toffoli circuit on basis vectors and on inputs with an entangled reference.
  For depolarizing noise it checks the trace normalization on arbitrary operators,
  the joint output with a reference, trace distance and all natural trace powers.
  For amplitude damping it checks the energy-basis matrix, both degradation
  thresholds and the minimum root fidelity with and without a reference.
  For the dual-rail code it refutes the single coherent loss operator in
  Exercise 8.23 and checks the joint output, both detection branches and the
  impossibility of deterministic exact recovery for positive loss.
  It also checks the unitary change between the two Kraus families of phase
  damping and the exponential evolution of populations and coherences. For
  Exercise 8.30 it separates the counterexample to the printed rate bound
  from the corrected bounds on rates and reciprocal times.
  For general Kraus sums it checks the equivalence between equal action on all
  operators and isometric mixing. It compares the Choi rank in any input basis
  with the least Kraus count and the least Stinespring environment dimension.
  The quantum Fano check uses a Kraus sum for fidelity and a separately chosen
  environment for entropy. It checks both dimension factors, the three exchange
  inequalities for successive channels, the recovery rate in qubits per use and
  the entropy balance for perfect recovery on a purification.
* [Entanglement.lean](Entanglement.lean) checks local protocols with and without
  the full classical record, including teleportation with a shared Bell pair.
  It checks spectral mixing, both directions of Nielsen's criterion with unequal
  local dimensions, the finite partial sum test and exact return of a catalyst.
* [CliffordCSS.lean](CliffordCSS.lean) checks both outcomes of signed Clifford
  channel comparison, including the global phase boundary. It checks adaptive
  sampling against branch traces, conditional stabilizers and row work. The four-qubit
  CSS checks cover sequential measurements and recovery after any single-qubit
  channel at a known location, including correlations with a reference.
* [ErrorCorrection.lean](ErrorCorrection.lean) compares compressed error products
  with exact recovery channels for subspaces and subsystems. It checks a common
  recovery for the error span, syndrome independence, the repetition encoder,
  both parity checks and recovery with a reference.
* [MultiControl.lean](MultiControl.lean) checks the exact length and gate set
  of the emitted instruction list, its action on each bit string and the return
  of one borrowed wire on arbitrary joint inputs.
* [Alberti.lean](Alberti.lean) separates the printed fidelity formula from
  the corrected formula and checks each against its own evidence.
* [Pauli.lean](Pauli.lean) checks commuting and anticommuting sign measurements,
  relative phase accumulation, compiled readout error and gate counts,
  sequential joint readout and the dimension of every independent stabilizer sector,
  separates exact operator equality from agreement up to phase on Pauli generators,
  and checks a single random unitary decomposition for an unread projective measurement,
  including its consequences for majorization and entropy.

The Carleman, measurement and quantum information checks are outside TrotterZoo.

Run `python scripts/check.py` from the repository root. After `lake build FQFP`,
the statement checks alone take one command.

```sh
lake env python tools/trotterzoo/check.py
```

The driver first compiles [Integrity.lean](../scripts/Integrity.lean), then the audit
files in the same temporary directory. It checks all audit declarations for
nonstandard axioms and traverses the proof terms. Adding an
audit file also requires importing it in [Verify.lean](../tools/trotterzoo/Verify.lean).
Name the audit theorems directly under `FQFP.Audit` for
[release replay](../tools/kernel/README.md). Nested helper lemmas are checked
through their uses. Both statement indexes must be nonempty and have unique
JSON keys. In `ProductFormula.lean` and `Simulation.lean`, every direct audit
theorem must appear in `claims.json` as a witness, supporting theorem,
equivalence or improvement. CI checks this correspondence in both directions.
No website checkout or local regression files are needed for CI.

## Quantum information

The [statement index](quantum.md) links each claim to its audit proof and
the library theorems used in that proof. Each entry in [quantum.json](quantum.json)
records the scope and the relevant conventions for units, normalization,
error or resource counting. The labels describe the stated scope only.

| Status | Required evidence |
| --- | --- |
| `proved` | An audit theorem proving the stated result. |
| `partial` | An audit theorem for the proved part and an explicit `gap` describing what remains. |
| `refuted` | An audit proposition P for the original claim and a proof of ¬P derived from a counterexample. |
| `corrected` | A separate proposition Q and a proof of Q under the same conventions as the refutation. |

Keep the `corrected` record in the original entry's `correction` field.
Use closed Lean definitions of type `Prop` for both `statement` fields,
quantifying all parameters in the definitions. Lean checks the full proof types.
The driver checks that the proof body reaches every named library theorem.
The interpretation of the source and the accuracy of the prose still require review.

### Signature levels

Register every theorem directly under `FQFP.Audit` in the quantum index.
The three separate topics in `Carleman.lean`, `ProductFormula.lean` and
`Simulation.lean` are outside this index. Put local helpers in a nested namespace.
Give each entry and each correction a `level` for its audit theorem and any
separate proposition. The `library` object records a level for each cited
theorem. The audit and its evidence may use different levels. For example,
one can state a physical consequence of a concrete calculation.

| Level | Scope |
| --- | --- |
| `physical` | Statements using physical objects and operations, independent of coordinates. |
| `concrete` | Statements exposing a representation, such as a vector, basis, operator or reconstruction formula. |

Use the same level wherever a declaration occurs. The driver rejects missing,
unknown and conflicting levels. It checks all `physical` signatures, including
implicit arguments, project type aliases and the definitions used to state an
audit proposition. It recognizes `CStarMatrix`, `Fin m → Fin n → ℂ` and
`WithLp p (Fin n → ℂ)` as coordinate representations. A single indexed family
`Fin n → ℂ` alone does not determine the intended interpretation.
It follows library signatures without unfolding their operations.
Theorem proofs can use any representation. On failure the diagnostic shows a path
from the indexed declaration to the forbidden type or basis. The additional
`highLevelAPI` list in [Integrity.lean](../scripts/Integrity.lean) protects
interfaces that need this guarantee even outside the index.

After editing the metadata or moving a declaration, regenerate the source links.
CI checks the generated file. These entries participate in kernel replay and
stay outside the TrotterZoo catalog.

```sh
lake env python tools/trotterzoo/check.py --write-index
```

## Evidence for a paper claim

[claims.json](claims.json) associates a TrotterZoo result ID with the specific
scope reviewed. Let P be the independently written target and Q the statement
of the cited library theorem. Use a named Lean theorem as the witness.
A direct application, an equivalence or a proof using a sharper bound can all
establish P. The evidence check follows proof terms after reducing local
definitions and lambda applications. Binder types and unused local proofs
do not establish a dependency. Reviewers assess the mathematical relevance
of each dependency. The published graph retains the original type and body edges.

| Relation | Evidence and interpretation |
| --- | --- |
| `exact` | Lean checks the full types of P and Q for definitional equality. |
| `equivalent` | Supply an `iff` theorem and use it to prove P. Lean compares both sides with Q and P, restoring any shared parameters. |
| `implies` | Prove P using Q, including any transformations or inequalities needed. This alone establishes coverage. |
| `reverse` | Prove Q with P as the final additional premise. Only P → Q is established. Leave coverage open. |
| `review` | Record the gap when neither implication has been established. |

For a Strengthened row, include a description and a separate theorem documenting
the improvement. Append the indicated suffix to the main witness name.

| Kind | Suffix | Evidence to review |
| --- | --- | --- |
| `constant` | `_strict` | Strict inequality of the numerical bounds under explicit nondegeneracy conditions |
| `assumptions` | `_weaker_assumptions` | Admissible data excluded by the paper's assumptions |
| `scope` | `_broader_scope` | Additional parameters or cases covered |
| `rate` | `_faster_rate` | An improved asymptotic comparison in the specified regime |

Lean checks the proofs and requires a strict comparison for a constant improvement.
The scope, the interpretation of each formula and the relevance of the improvement
still require review. In particular, changing a power inside a norm can change
cancellation. A type mismatch gives no ordering of the bounds.

## Refreshing TrotterZoo

Select a clean, built library revision and set the site's `commit` to its full
Git SHA. The site is a separate checkout. From FQFP, run

```sh
lake env python tools/trotterzoo/check.py --site /path/to/TrotterZoo
```

This updates the site's source links, signature and axiom report, independent
proof files and project declaration graph. It includes the type and body edges
of reachable private and generated declarations. External dependencies enter
the axiom audit but are omitted from the graph. The library SHA pins FQFP.
Separate digests identify the accompanying audit files and catalog. Review the
changes, then run `node --test evidence.test.mjs` and `node build.mjs` in the site.
