# Foresight Quantum Formalization Projects (FQFP)

FQFP is a Lean 4 library developed by a research group at Shanghai Fuxi Quantum Technology Co., Ltd.
It builds on Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.37.0).
The modules under `FQFP/` are organized by mathematical
subject, following roughly the same layout as Mathlib.

## Project history

Bingyu Xia started this repository to formalize the opening chapters of
Chris Heunen and Jamie Vicary’s [*Categorical Quantum Mechanics: An Introduction*][cqm].

We later used DeepSeek V4 Pro through the DeepSeek harness to formalize
the product-formula error bounds in [*A Theory of Trotter Error*][childs] by
Andrew M. Childs, Yuan Su, Minh C. Tran, Nathan Wiebe, and Shuchen Zhu.
During that work, we incorporated selected results from two of Jue Xu’s Lean 4
repositories. [Lean-BCH][bch] formalizes the Baker-Campbell-Hausdorff formula
in complete normed algebras and gives explicit bounds on the remainder.
[Lean-Trotter][trotter] proves convergence rates and error bounds for the
Lie-Trotter product formula, Strang splitting, and the fourth-order Suzuki formula.

We then began formalizing the main results of *Trotter Error
Bounds in Lean 4 with a Cancellation-Aware Analysis of the Fourth-Order Suzuki
Formula*. [TrotterZoo][trotterzoo] tracks which product-formula results we
have formalized in FQFP. Its [catalog][trotter-catalog] lists the assumptions
and status of each result alongside the source paper and the corresponding
Lean declarations, where available.

We adapted the basic quantum information interfaces in [`FQFP/CQM/Qudit`](FQFP/CQM/Qudit)
from [Physlib’s `QuantumInfo` library][quantuminfo]. The core interfaces in
[`FQFP/QuantumProgram`](FQFP/QuantumProgram) come from
[`qedia/quantum-formal-verification`][qfv] and
[Google DeepMind’s `formal-quantum-computation`][fqc].

Several quantum information and algorithm results adapt [AxQMLib][axqm] to
FQFP's existing states, channels, instruments and programs. Each adapted file
records its sources and the upstream revision.

[axqm]: https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6
[cqm]: https://www.cs.ox.ac.uk/files/7051/notes.pdf
[childs]: https://arxiv.org/abs/1912.08854
[bch]: https://github.com/Jue-Xu/Lean-BCH
[trotter]: https://github.com/Jue-Xu/Lean-Trotter
[trotterzoo]: https://github.com/BryceT233/TrotterZoo
[trotter-catalog]: https://brycet233.github.io/TrotterZoo/
[quantuminfo]: https://github.com/leanprover-community/physlib/tree/master/QuantumInfo
[qfv]: https://github.com/qedia/quantum-formal-verification
[fqc]: https://github.com/google-deepmind/formal-quantum-computation/tree/main

## Library structure

- [CategoryTheory](FQFP/CategoryTheory) covers dagger categories, monoidal
  structure, states, and measurements as foundations for categorical quantum
  mechanics. The category of relations gives a concrete model.
- [CQM](FQFP/CQM) formalizes quantum teleportation and finite-dimensional
  quantum information. The qudit modules cover states, measurements, and
  quantum channels and their dilations. They also give bounds involving
  fidelity, trace distance, and entropy. [Measurement comparisons](FQFP/CQM/Qudit/Error/MeasurementComparison.lean)
  use channels into a common system to bound errors between systems of different
  dimensions. A vanishing uniform bound yields a normalized limiting distribution
  with the same error bound.
- [Local operations and classical communication](FQFP/CQM/Qudit/ResourceTheory/LOCC.lean)
  are finite protocol trees. Deterministic conversion requires the same target
  on every branch of positive probability. A [transcript](FQFP/CQM/Qudit/ResourceTheory/LOCCTranscript.lean)
  records the entire path as one instrument outcome. Forgetting the record
  recovers the protocol channel. With the transcript discarded,
  [separable states](FQFP/CQM/Qudit/ResourceTheory/Entanglement.lean) are exactly
  the states preparable from empty registers. Local protocols cannot increase
  relative entropy of entanglement or global robustness on the unread output.
  [Teleportation](FQFP/QuantumProgram/Examples/TeleportationLOCC.lean) uses one
  shared Bell pair and one of four classical messages, preserving correlations
  with an arbitrary finite reference. The [recorded protocol](FQFP/QuantumProgram/Examples/TeleportationTranscript.lean)
  also agrees with the teleportation program on the joint message and output.
- [Spectral majorization](FQFP/CQM/Qudit/State/Majorization.lean) characterizes
  mixtures of unitary images. [Nielsen's criterion](FQFP/CQM/Qudit/ResourceTheory/SchmidtMajorization.lean)
  decides deterministic pure-state conversion by finite LOCC, even when local
  dimensions change. For each k below the target Schmidt rank, the sum of the k
  largest squared Schmidt coefficients of the input must be at most that of
  the target. An [entanglement catalyst](FQFP/CQM/Qudit/ResourceTheory/Catalysis.lean)
  enables an otherwise impossible conversion and returns uncorrelated with the target.
- [Alberti's formula](FQFP/CQM/Qudit/Error/Alberti.lean) identifies the squared
  fidelity with an infimum over positive definite tests. The proof includes
  singular and noncommuting states. A pair of qubit states shows why the
  square is needed with FQFP's root fidelity convention.
- [Product-state capacity](FQFP/CQM/Qudit/Channel/Capacity/ProductStateCapacity.lean)
  proves the Holevo–Schumacher–Westmoreland theorem for independent channel uses
  with product inputs and collective decoding. A finite-block bound controls the
  average error. Discarding high-error messages gives vanishing maximum error at
  every nonnegative rate below the single-use Holevo information, in nats per use.
- [Quantum error correction](FQFP/CQM/Qudit/ErrorCorrection/Channel.lean)
  characterizes exact recovery by the Knill–Laflamme conditions. One recovery
  works for every channel with Kraus operators in the span of the correctable
  errors. Recoveries compose in sequence and in parallel. For a
  [logical subsystem](FQFP/CQM/Qudit/ErrorCorrection/Subsystem.lean), the decoder
  may discard a gauge subsystem while preserving all logical correlations.
  The [three-qubit repetition code](FQFP/QuantumProgram/Examples/BitFlipRecovery.lean)
  corrects the identity and the three single bit flips. Its program measures
  [two commuting Z parities](FQFP/QuantumProgram/Examples/BitFlipStabilizer.lean)
  and uses their outcomes to select the correction.
- [Reversible bit programs](FQFP/QuantumProgram/Circuit/CliffordT/Reversible.lean)
  lift to exact quantum operators when each instruction preserves basis phases.
  The [multi-controlled X generator](FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean)
  returns a list of native Toffoli instructions on k controls, a target and one
  [borrowed qubit](FQFP/QuantumProgram/Logic/Register/BorrowedAncilla.lean).
  It emits 4 gates for k = 3, 10 for k = 4 and 8(k − 3) for k ≥ 5.
  The list includes all gates that restore the borrowed qubit, even when it
  starts entangled with a reference. These counts assume unrestricted placement
  and exclude hardware routing and decomposition of a Toffoli.
- [Pauli tomography](FQFP/QuantumProgram/Circuit/PauliString/Readout.lean)
  reconstructs the density operator of a qubit register from exact expectations.
  Each local choice of X, Y or Z gives a joint measurement, including on
  entangled states. For a nonempty register, covering every nonidentity Pauli
  word requires all `3 ^ n` settings. Agreement of the output distributions on
  every pure input determines a channel.
- [Normal states](FQFP/CQM/NormalState) extend density operators and finite-outcome
  measurements to arbitrary complex Hilbert spaces. Orthogonal projections converging
  strongly to the identity give normalized truncations converging in trace distance.
  For a projection commuting with the state, the distance equals the discarded probability.
  [Finite-dimensional compatibility](FQFP/CQM/NormalState/Finite.lean) connects this
  theory to qudit states and proves their approximation property. Conversion
  commutes with isometries. Pulling an ambient measurement back to the qudit
  preserves every outcome probability on embedded states.
  [Extending a measurement](FQFP/CQM/NormalState/MeasurementExtension.lean)
  adds one outcome for the orthogonal complement. Its probability is the
  discarded mass. Conditioning on success gives the measurement distribution
  of the compressed state whenever the retained mass is positive.
- [Hamiltonians](FQFP/CQM/NormalState/Hamiltonian.lean) use spectral integration for
  real-time evolution and heat operators. For a [discrete spectrum](FQFP/CQM/NormalState/Gibbs.lean),
  the heat operator is trace class exactly when the Boltzmann weights are summable.
  Finite mode simulations approximate any normal input uniformly over all real times.
  For the [harmonic oscillator](FQFP/CQM/NormalState/Oscillator.lean) with gap Δ and
  inverse temperature β, retaining the first N levels gives thermal trace distance
  `exp(-β Δ N)`. Every [extended measurement on these levels](FQFP/CQM/NormalState/OscillatorMeasurement.lean)
  attains this distance in total variation at every time.
  [Simulation bounds](FQFP/CQM/NormalState/Dynamics.lean) also account
  for preparation, spatial, time-stepping, circuit and measurement errors.
- [Algebra](FQFP/Algebra) develops the Baker-Campbell-Hausdorff (BCH)
  expansion and uses identities between noncommutative words to verify the
  commutator coefficients in the fourth-order Suzuki formula.
- [Analysis](FQFP/Analysis) proves bounds on the BCH remainder and the error
  in Trotter-Suzuki product formulas. These include estimates that account for
  cancellation in the fourth-order formula. See the [Trotter error formalization](https://brycet233.github.io/TrotterError/).
- [Carleman](FQFP/Carleman) studies finite truncations of the Carleman
  linearization of polynomial ODEs. It gives conditional error bounds, solves
  two scalar quadratic models, and studies polynomial closure for a two-mode
  Burgers system. For the [damped equation](FQFP/Carleman/DampedQuadratic.lean)
  `x′ = c x² − b x` with `x(0) = a`, `b > 0` and `ac ≤ b`, the truncations converge
  uniformly on the forward half-line exactly when `−b ≤ ac < b`.

Import `FQFP` for the whole library. For fewer dependencies, import individual
modules such as `FQFP.Algebra.Lie.BCH.Coefficients`,
`FQFP.Analysis.Normed.Algebra.ProductFormula.ErrorBounds`, or
`FQFP.CategoryTheory.Dagger.Basic`.

`FQFP.lean` is the only umbrella file. It directly imports each project module
that no other project module publicly imports. When adding a module, follow
only `public import` edges to decide whether it needs an entry. The integrity
check reports missing exports and redundant direct imports. Existing names
in the `FQFP.BCH` and `TrotterError` namespaces remain available.

Place new shared results under the mathematical subject they extend. Keep the
algebraic foundations independent of this project's analysis and application
modules.

## Build and use

Install [Elan](https://github.com/leanprover/elan), then clone and build FQFP.
Elan selects the Lean version recorded in [`lean-toolchain`](lean-toolchain).

```sh
git clone https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects.git FQFP
cd FQFP
lake exe cache get
lake cache get --package=TauCeti --mappings-only
lake build FQFP
```

The first cache command downloads Mathlib files for the revision pinned in
[`lake-manifest.json`](lake-manifest.json). The optional second command lets Lake
fetch TauCeti artifacts on demand. The build uses selected modules for trace ideals,
projections and the [Fourier transform](FQFP/QuantumProgram/Circuit/Fourier/DFT.lean).

FQFP’s theorems use only Lean’s standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. To inspect a result, save the following as `Example.lean` in
the repository root and run `lake env lean Example.lean`. The first command
after the import prints the theorem’s statement and the second lists its axioms.

```lean
import FQFP.CQM.Qudit.Channel.QDrift

#check Qudit.qDriftStep_eq_ofUnitary_of_single
#print axioms Qudit.qDriftStep_eq_ofUnitary_of_single
```

## Checks

Run `python scripts/check.py` to reproduce CI. It verifies the Shor baseline,
builds the library, runs both linters and invokes
[`Integrity.lean`](scripts/Integrity.lean) to check public module coverage and
audit transitive axiom dependencies. CI also compiles the independent
[statement audits](audit/README.md) with warnings treated as errors. They
derive selected paper claims from library results and check the evidence
behind TrotterZoo's Strengthened entries.

The [quantum information index](audit/quantum.md) links statements and their
conventions to checked proofs. For an erratum the audit checks the negation
of the original claim and the corrected theorem separately. Partial results
list what remains open. See [the audit guide](audit/README.md#quantum-information)
for how to update the index.

The integrity check follows public and private imports from mathematical
foundations and rejects paths into `CQM` or `QuantumProgram`. Each quantum
audit and each library theorem it cites must declare a
[signature level](audit/README.md#signature-levels) in [quantum.json](audit/quantum.json).
The audit driver checks every `physical` signature for coordinate types, including
those hidden by project aliases. Use `concrete` for statements that intentionally
expose a representation. Proofs at both levels may use coordinates. The
`highLevelAPI` list in the integrity script protects additional public interfaces.
Diagnostics include the dependency path.

For paper releases, [replay the exported proofs](tools/kernel/README.md)
with Lean and Nanoda. The manual workflow publishes the proof terms, declaration
list, checker logs and SHA-256 digests as a GitHub Actions artifact.

Keep one-off Lean probes in `scratch/` and local regression tests in `FQFPTest/`.
Git ignores both directories. A fresh clone can run all CI checks without them.

Run `python scripts/check.py --local` to run the CI checks followed by every
`.lean` file under `FQFPTest/`, including subdirectories. This option requires
at least one local test and reports all failing files. To run one test after
building the library, use `lake env lean FQFPTest/<file>.lean`.
