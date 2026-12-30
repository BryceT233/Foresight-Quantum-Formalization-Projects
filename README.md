# Foresight Quantum Formalization Projects (FQFP)

[Quantum Library](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/) ·
[中文图书馆](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/zh/) ·
[Lean API documentation](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/docs/)

FQFP is a Lean 4 library developed by a research group at Shanghai Fuxi Quantum Technology Co., Ltd.
It builds on Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/main-2026-12-27).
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

This work grew into [TrotterZoo][trotterzoo], described in
[*TrotterZoo: A Lean 4 Library for Product Formulas*][trotterzoo-paper]
by Bingyu Xia, Jue Xu, and Yue Wang. Its [catalog][trotter-catalog] links
product-formula results to their assumptions, formalization status, source
papers, and corresponding Lean declarations in FQFP.

[cqm]: https://www.cs.ox.ac.uk/files/7051/notes.pdf
[childs]: https://arxiv.org/abs/1912.08854
[bch]: https://github.com/Jue-Xu/Lean-BCH
[trotter]: https://github.com/Jue-Xu/Lean-Trotter
[trotterzoo]: https://github.com/BryceT233/TrotterZoo
[trotterzoo-paper]: https://arxiv.org/abs/2611.27359
[trotter-catalog]: https://brycet233.github.io/TrotterZoo/

We adapted the basic quantum information interfaces in [`FQFP/CQM/Qudit`](https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects/blob/master/FQFP/CQM/Qudit) from [Physlib’s `QuantumInfo` library](https://github.com/leanprover-community/physlib/tree/master/QuantumInfo). The core interfaces in [`FQFP/QuantumProgram`](https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects/blob/master/FQFP/QuantumProgram) come from [`qedia/quantum-formal-verification`](https://github.com/qedia/quantum-formal-verification) and [Google DeepMind’s `formal-quantum-computation`](https://github.com/google-deepmind/formal-quantum-computation/tree/main). We also adapted results in quantum information and quantum algorithms from [AxQMLib](https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6) to use FQFP’s existing definitions of states, channels, instruments and programs. Each adapted file identifies its sources and the corresponding upstream commit.

## Quantum search and query complexity

[Query](FQFP/QuantumProgram/Query) counts one call to a fixed oracle followed by an
input-independent unitary per step. Preparation is included in the initial state.

* [Amplitude amplification](FQFP/QuantumProgram/Query/Amplification.lean) works for any
  pure input and target subspace. With initial success probability sin² θ, the two
  reflections rotate by 2θ per query and give success sin²((2k + 1)θ) after k calls.
* [Grover search](FQFP/QuantumProgram/Query/Grover.lean) assumes the number M of marked
  labels is known, with 1 ≤ M ≤ N. At most (π/4)√(N/M) calls suffice for success at
  least 1/2. The [hybrid argument](FQFP/QuantumProgram/Query/LowerBound.lean) shows
  that even average success p over all M-element sets requires at least (√(pN/M) − 1)/2
  calls in the same phase-oracle model.
* [Continuous search](FQFP/QuantumProgram/Query/Continuous.lean) uses the sum of the
  marked and initial projectors. For uniform preparation and M > 0, the exact evolution
  reaches the uniform solution state up to phase at time (π/2)√(N/M), in units with ℏ = 1.
  Replacing the marked projector by the rank-one projector onto that state gives the
  same trajectory. Direct coupling transfers the state in time π/2 for real overlap.
* [Exact search](FQFP/QuantumProgram/Query/Exact.lean) alternates two projector evolutions
  of equal duration. Tuning that duration to the initial overlap gives exact success in
  fewer than (π/4)√(N/M) + 1 pairs for uniform input. Physical times and pairs of
  evolutions do not by themselves count calls to a fixed phase oracle.
* [Bit queries](FQFP/QuantumProgram/Query/Polynomial.lean) use an XOR answer bit and a
  finite workspace. Complex amplitudes have degree at most k and event probabilities have
  multilinear degree at most 2k. A [zero-error certificate for OR = 0](FQFP/QuantumProgram/Query/ZeroError.lean)
  requires at least N calls even when the algorithm may return an inconclusive outcome.

## Quantum information theory

* [Hermitian majorization](FQFP/Analysis/Matrix/HermitianMajorization.lean) characterizes
  convex mixtures of unitary conjugates by the ordered eigenvalue sums. The matrices
  can have negative eigenvalues and need no trace normalization.
* [Conditional entropy](FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalSubadditivity.lean)
  is subadditive in either argument and jointly. The proofs cover singular states.
* [One-way LOCC](FQFP/CQM/Qudit/ResourceTheory/OneWay.lean) reduces deterministic
  pure-state conversion to Alice measuring once and Bob applying a unitary selected
  by her message. Bob keeps the same system. If each local measurement has one
  operator per outcome, the reduction also supplies one operator per message
  without assuming target purity. For general instruments and a pure input,
  Bob’s marginal determines which mixed targets admit this one-way conversion.
* [Teleportation](FQFP/CQM/Qudit/Teleportation/Resource.lean) accepts arbitrary shared
  states. Alice may merge outcomes before announcing a label. A fixed recovery
  channel for that label forces the conditional output to distinguish all
  possible inputs. With the [standard Bell corrections](FQFP/QuantumProgram/Examples/TeleportationLOCC.lean),
  the output’s root fidelity with the input is at least the shared pair’s root
  fidelity with the ideal Bell pair.
* [Amplitude damping](FQFP/CQM/Qudit/Channel/AmplitudeDampingMasterEquation.lean)
  solves the spontaneous emission equation and identifies the forward solution
  with the Kraus channel of decay probability 1 − exp(−rt).
* [Typical subspaces](FQFP/CQM/Qudit/Entropy/VonNeumann/TypicalSubspace.lean)
  have weight tending to one and matching exponential rank bounds. For any rate
  R below entropy in nats, all projections of rank at most exp(NR) have uniformly
  vanishing weight on N independent copies.

See the [independent statements](audit/QuantumInformationBounds.lean) for the
quantifiers and conventions used in these results.

## Classical information theory

The [classical modules](FQFP/CQM/Qudit/Classical) adapt the Shannon coding theorems
from [AxQMLib](https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6/ToMathlib/InformationTheory)
to `Convexity.StdSimplex` and `Qudit.MemorylessChannel`. Entropies and mutual information
are in nats. Operational rates are in bits per symbol or channel use.

* [Source coding](FQFP/CQM/Qudit/Classical/SourceCoding.lean) gives reliable compression
  above the entropy rate and a strong converse below it. A [tagged fallback](FQFP/CQM/Qudit/Classical/VariableLength.lean)
  also gives zero-error compression with variable output length.
* [Channel coding](FQFP/CQM/Qudit/Classical/ChannelCoding.lean) identifies the capacity
  for vanishing maximum error with the maximum single-use mutual information divided
  by `Real.log 2`. See [binary examples](FQFP/CQM/Qudit/Classical/BinaryChannels.lean)
  and [data processing](FQFP/CQM/Qudit/Classical/DataProcessing.lean) for applications.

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
with Lean, con-leche and con-ron. The manual workflow publishes the proof terms, declaration
list, checker logs and SHA-256 digests as a GitHub Actions artifact.

Keep one-off Lean probes in `scratch/` and local regression tests in `FQFPTest/`.
Git ignores both directories. A fresh clone can run all CI checks without them.

Run `python scripts/check.py --local` to run the CI checks followed by every
`.lean` file under `FQFPTest/`, including subdirectories. This option requires
at least one local test and reports all failing files. To run one test after
building the library, use `lake env lean FQFPTest/<file>.lean`.
