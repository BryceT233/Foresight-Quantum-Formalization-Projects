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
* [ChannelMixture.lean](ChannelMixture.lean) compares binary entropy exchange in
  independent environments and checks finite channel mixing with a reference.
  It bounds the gain in exchange entropy and the loss of coherent information
  by the label entropy, then checks capacity bounds in qubits per use for
  arbitrary mixtures and random unitary channels.
* [CHSH.lean](CHSH.lean) checks the commutator sign in Nielsen and Chuang's
  setting order, Tsirelson's bound for mixed states and the conditions for
  violation. It sums the eight winning events, checks attainment on the Bell
  pair and verifies the noise threshold against an explicit mixture.
* [Measurement.lean](Measurement.lean) checks total variation with the half
  trace norm and retains a uniform comparison budget in a normalized limit.
  It compares zero spectral variance with the action of the observable
  on the range of the density operator, including mixed states.
  It checks that local Pauli readouts distinguish channels with two-qubit
  outputs on all pure inputs. It also checks that one family of 4^m pure inputs
  suffices for arbitrary m-to-n qubit channels with exact local readout.
  It checks that qudit evolution followed by compressed
  measurement reproduces the ambient distribution.
* [Query.lean](Query.lean) checks the rotation matrix, amplitude amplification,
  worst-case and average search bounds, equal-phase search, continuous transfer
  to the uniform solution, direct coupling, amplitude and probability degrees,
  and the zero-error bound for Boolean bit queries.
* [ProcessTomography.lean](ProcessTomography.lean) checks that three qubit inputs
  can miss distinct physical channels and four pure inputs suffice. It checks
  the exact span criterion and the preparation count with local Pauli readout,
  including the empty output register.
  It also checks the exact commuting cutoff formula and a single qudit
  approximation that works for every finite measurement of a normal state.
  The spectral simulation check uses one finite state and one family of
  evolutions for all times and measurements. The extension checks cover
  embedded qudits, positive retention and zero retention. For the oscillator,
  the thermal tail equals both the failure probability and the total variation
  distance from the finite simulation.
* [EntropyContinuity.lean](EntropyContinuity.lean) compares the full trace norm in
  the two Fannes inequalities with the half norm in the Fannes–Audenaert bound.
  It checks the extended small-error range, the cap for a distance tolerance
  and attainment of the maximum qubit entropy gap at every exact distance.
  It also checks the change in Holevo information under mean output error and
  the change in product-state capacity under uniform error on pure inputs.
  The state difference check compares both orthogonal parts with half the
  trace norm. The mixing check allows zero-weight labels. The conditional
  entropy and mutual information bounds use only the left subsystem dimension.
* [CopyDiscrimination.lean](CopyDiscrimination.lean) checks the finite-copy error
  for pure signals in terms of absolute inner products. For mixed signals it
  tests whether any sequence of joint measurements can achieve vanishing
  average error when the sender repeats a single draw.
* [EntropyEquality.lean](EntropyEquality.lean) tests strict entropy concavity on
  positive-weight labels, the unitary orbit criterion for unital channels, and
  disturbance by unread projective measurements. It compares maximal mixing
  gain with zero pairwise fidelity and exact square-root decoding, and maximal
  exchange gain with perfect branch discrimination. It checks exchange equality
  on an arbitrary purification, full-support channel tomography, and a qubit
  reset example where a pure input fails to distinguish two channels.
* [Helstrom.lean](Helstrom.lean) checks attainment of trace distance over finite
  measurements. It compares binary success with the minimum weighted error on
  the optimal testing curve, including priors zero and one. For equal priors
  it checks both quantities directly in terms of trace distance.
* [QuantumBirkhoff.lean](QuantumBirkhoff.lean) checks that a single unitary
  mixture realizes a unital qubit channel on all operators. It checks the
  Werner–Holevo formula in odd dimensions and the exact dimension threshold
  for counterexamples, including even dimensions and the trivial systems.
* [QuantumInformationBounds.lean](QuantumInformationBounds.lean) compares spectral
  sums for general Hermitian matrices and checks the conditional entropy inequalities.
  It checks the single-operator LOCC reduction separately from the mixed-target
  obstruction for general instruments. It also checks merged teleportation labels,
  recovery, noisy Bell pairs, the emission equation and its Kraus realization,
  both typical rank bounds and the uniform small-subspace converse.
* [QuantumInformation.lean](QuantumInformation.lean) expands the two suprema
  in the product-state capacity theorem and checks achievability with the
  requested message counts and vanishing maximum error. It also checks the
  four-Toffoli circuit on basis vectors and on inputs with an entangled reference.
  It checks existence of stationary states, uniqueness under strict contraction
  and a common stationary state for commuting families. For a channel mixed
  with replacement it checks the exact trace distance after any number of steps
  and convergence for positive replacement probability.
  For bit flips it checks the stationary states, failure of strict contraction
  and the exact convergence rate. When the flip probability `p` is at most
  `1/2`, it checks equivalence to an unread X measurement with probability `2p`.
  It also checks that two deterministic flips restore every input.
  For depolarizing noise it checks the trace normalization on arbitrary operators,
  the joint output with a reference, trace distance and all natural trace powers.
  It checks the purity criterion in arbitrary finite dimension and verifies
  unique Bloch coordinates, purity and trace distance for qubits.
  For two finite ensembles it checks the trace distance bound with the smaller
  prior at each label and the root fidelity bound with geometric mean weights.
  For a family with perfect readout it checks both classical formulas exactly.
  The Bures angle checks cover the metric laws, channel contractivity and
  trace-distance bounds. They verify that a worst-case input exists and
  compare composed root-fidelity guarantees with the angular error bound.
  For sequences of changing systems they include the initial state error.
  The discrimination checks express the no-error requirement directly in
  outcome probabilities. They verify the pure and mixed existence criteria,
  the dimension bound, a per-label guarantee for the randomized detector
  and fidelity bounds on inconclusive outcomes and equal-prior success.
  The square-root decoder checks cover singular mixtures, zero priors,
  recovery of the weighted inputs from the effects, and symmetry of the
  joint input-output probabilities. They compare average success with any
  finite measurement using distinct correct outcomes.
  The cloning checks cover affine maps with a common blank, the exact joint
  error of broadcasting a binary mixture and a lower bound for approximate
  cloning. The information gain checks distinguish product outputs for mixed
  signals from unchanged marginals for pure signals. They also compare the
  probabilities of every outcome of a finite instrument. A qubit example
  shows why preserving the signal marginals alone no longer suffices when
  one input is mixed.
  For amplitude damping it checks the energy-basis matrix, both degradation
  thresholds, minimum root fidelity and maximum angle with and without a reference.
  In the computational basis it also checks the least uniform trace-distance
  factor and convergence to the ground state for positive damping.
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
  For a fixed input it checks that any chosen Kraus label can carry the entire
  entanglement fidelity without changing the map on operators. It compares
  the average squared fidelity with the purification guarantee and checks
  exact recovery on positive-weight labels. A phase flip separates perfect
  average fidelity from perfect entanglement fidelity. Above the entropy rate the same
  compression code must work for all ensembles of the block density.
  The subspace checks compare pure-state losses on the support with the loss
  for any extension of the input. They also check the conversion to root fidelity.
  Depolarization gives an exact minimum over joint inputs and realizes the
  factor of three halves on a qubit.
  The quantum Fano check uses a Kraus sum for fidelity and a separately chosen
  environment for entropy. It checks both dimension factors, the three exchange
  inequalities for successive channels, the recovery rate in qubits per use and
  the entropy balance for perfect recovery on a purification.
* [Entanglement.lean](Entanglement.lean) checks local protocols with and without
  the full classical record, including teleportation with a shared Bell pair.
  It checks spectral mixing, both directions of Nielsen's criterion with unequal
  local dimensions, the finite partial sum test and exact return of a catalyst.
* [Stabilizer.lean](Stabilizer.lean) checks generator independence, single sign
  flips, quadratic Clifford synthesis, encoding and recovery on signed sectors.
* [ClassicalCoding.lean](ClassicalCoding.lean) checks exact recovery probabilities
  for fixed-length compression, zero-error variable-length coding, the maximum-error
  channel coding theorem and the capacity bound for cascades. It checks both binary
  capacity formulas and separates the unrestricted erasure comparison from its
  correction for positive crossover probabilities up to one half.
* [CliffordCSS.lean](CliffordCSS.lean) checks both outcomes of signed Clifford
  channel comparison, including the global phase boundary. It checks adaptive
  sampling against branch traces, conditional stabilizers and row work. The four-qubit
  CSS checks cover sequential measurements and recovery after any single-qubit
  channel at a known location, including correlations with a reference.
* [ErrorCorrection.lean](ErrorCorrection.lean) compares compressed error products
  with exact recovery channels for subspaces and subsystems. It checks a common
  recovery for the error span, syndrome independence, the repetition encoder,
  both parity checks and recovery with a reference. It checks the Kraus
  variance formula in input-first trace order and the support criterion for
  perfect recovery. One full-support purified test must detect exact correction.
  A maximally entangled test bounds the loss for every joint logical input.
* [MultiControl.lean](MultiControl.lean) checks the exact length and gate set
  of the emitted instruction list, its action on each bit string and the return
  of one borrowed wire on arbitrary joint inputs.
* [Alberti.lean](Alberti.lean) separates the printed fidelity formula from
  the corrected formula and checks each against its own evidence.
* [PauliChannel.lean](PauliChannel.lean) checks exactly which diagonal Bloch
  maps are channels, the unique probabilities in I, X, Y, Z order, the range
  of isotropic scaling and the conversion from replacement probability.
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

The driver compiles [AxiomBatch.lean](../scripts/AxiomBatch.lean),
[Integrity.lean](../scripts/Integrity.lean) and the audit files in the same
temporary directory. The library and audit checks each share Lean's dependency
cache across declarations and reject unresolved dependencies. The driver checks
all audit declarations for nonstandard axioms and traverses the proof terms. Adding an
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
