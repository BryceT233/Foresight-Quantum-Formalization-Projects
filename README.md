# Foresight Quantum Formalization Projects (FQFP)

FQFP is a Lean 4 library developed by a research group at Shanghai Fuxi Quantum Technology Co., Ltd.
It builds on Mathlib. The modules under `FQFP/` are organized by mathematical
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
  fidelity, trace distance, and entropy.
- [Algebra](FQFP/Algebra) develops the Baker-Campbell-Hausdorff (BCH)
  expansion and uses identities between noncommutative words to verify the
  commutator coefficients in the fourth-order Suzuki formula.
- [Analysis](FQFP/Analysis) proves bounds on the BCH remainder and the error
  in Trotter-Suzuki product formulas. These include estimates that account for
  cancellation in the fourth-order formula. See the [Trotter error formalization](https://brycet233.github.io/TrotterError/).
- [Carleman](FQFP/Carleman) studies finite truncations of the Carleman
  linearization of polynomial ODEs. It gives conditional error bounds, works
  through a scalar quadratic example, and studies polynomial closure for a
  two-mode Burgers system.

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

## Quantum information and algorithms

[`Qudit.toHilbCat`](FQFP/CQM/Qudit/HilbCat.lean) embeds qudits fully faithfully
into the category of Hilbert spaces. It preserves the dagger and identifies
the qudit model with the finite-dimensional part of `HilbCat`.

For qudit scalars and inner products, import
[`FQFP.CQM.Qudit.Scalar`](FQFP/CQM/Qudit/Scalar.lean).
[`FQFP.CQM.Qudit.Measurement.Basis`](FQFP/CQM/Qudit/Measurement/Basis.lean)
adds Born probabilities for orthonormal bases.
[`FQFP.CQM.Qudit.Measurement.Basic`](FQFP/CQM/Qudit/Measurement/Basic.lean)
also provides the coordinate map into an orthogonal sum and the qubit examples.
At the categorical level, a finite complete disjoint family in a preadditive
dagger category [resolves the identity](FQFP/CategoryTheory/Monoidal/Measurement.lean)
without a choice of biproduct.

The [interface examples](FQFPTest/QuantumInformation.lean) show how these
results compose. The links below point to the defining modules.

| Result | Scope |
| --- | --- |
| [Instrument.Defers](FQFP/CQM/Qudit/Measurement/Deferred.lean) | Equality of unnormalized branches under relabelling and outcome-dependent channels, including zero-probability branches. |
| [FourierIteration.defers_qft](FQFP/QuantumProgram/Circuit/Fourier/Semiclassical.lean) | Forward QFT readout on arbitrary inputs using local measurement vectors. Each measurement depends only on previously reported bits. |
| [PhaseEstimation.joint_readout](FQFP/QuantumProgram/PhaseEstimation/JointMeasurement.lean) | Joint law of the phase word and an orthonormal eigenstate label after the inverse QFT. |
| [IsSchmidtDecomposition.schmidtCoefficients_eq](FQFP/CQM/Qudit/State/Composite/SchmidtSpectrum.lean) | Recover the multiset of coefficients, rank and entropy from a supplied decomposition. |
| [Density.exists_convexRoof_eq](FQFP/CQM/Qudit/State/ConvexRoof/Attainment.lean) | Continuous costs attain their minimum on a pure decomposition with at most d² labels. This includes entanglement of formation. |
| [Density.entanglementOfFormation_eq_zero_iff](FQFP/CQM/Qudit/State/ConvexRoof/Attainment.lean) | Entanglement of formation vanishes exactly on separable states. |
| [QuantumChannel.exists_holevoChi_eq](FQFP/CQM/Qudit/Channel/Holevo/Attainment.lean) | For positive input dimension d, at most d² pure inputs attain the single-use optimum. |
| [ProductStateCode.information_le_mul_holevoChi](FQFP/CQM/Qudit/Channel/Capacity/ProductState.lean) | A joint decoder extracts at most n times the single-use Holevo information from n product inputs, in nats. |
| [Shor.card_factors_orderOf_ge](FQFP/QuantumProgram/Examples/Shor/Factor.lean) | For an odd modulus greater than one with k distinct prime factors, at least a fraction $1 - 2^{1-k}$ of units yield a factor given the exact order. |
| [Shor.Baseline.verified](FQFP/QuantumProgram/Examples/Shor/Baseline.lean) | The [current 12-round baseline](tools/shor/README.md#current-baseline) for N = 1537 and a = 2 passes the packed modular arithmetic and measurement correction checks. Its worst-case cost is 3419 CX gates. |
| [PauliString.exists_simulation](FQFP/QuantumProgram/Circuit/PauliString.lean) | A real Pauli expansion gives a Trotter error bound and a count of Pauli exponentials, including the identity term. |
| [StraightLine.not_within_of_input](FQFP/QuantumProgram/Circuit/StraightLine/ErrorWitness.lean) | An input exceeding the tolerance refutes a proposed operator-norm certificate. |

## Build and use

Install [Elan](https://github.com/leanprover/elan), then clone and build FQFP.
Elan selects the Lean version recorded in [`lean-toolchain`](lean-toolchain).

```sh
git clone https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects.git FQFP
cd FQFP
lake exe cache get
lake build FQFP
```

The cache command downloads precompiled Mathlib files for the revision pinned in
[`lake-manifest.json`](lake-manifest.json). The last command builds the FQFP library.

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

To run the same checks as CI, use `python scripts/check.py`. It builds the
library, runs both linters, checks that `FQFP` publicly imports every module
under `FQFP/` directly or transitively, audits transitive axiom dependencies with
[`Integrity.lean`](FQFPTest/Integrity.lean), and runs the tracked regression
tests in [`FQFPTest/`](FQFPTest). Only scripts used by CI are tracked in
`scripts/`.

Keep local Lean probes in `scratch/` and local regressions in `FQFPTest/`. Run an
individual regression with `lake env lean FQFPTest/<file>.lean`.
