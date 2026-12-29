# Foresight Quantum Formalization Projects (FQFP)

[Quantum Library](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/) ·
[中文图书馆](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/zh/) ·
[Lean API documentation](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/docs/)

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

This work grew into [TrotterZoo][trotterzoo], described in
[*TrotterZoo: A Lean 4 Library for Product Formulas*][trotterzoo-paper]
by Bingyu Xia, Jue Xu, and Yue Wang. Its [catalog][trotter-catalog] links
product-formula results to their assumptions, formalization status, source
papers, and corresponding Lean declarations in FQFP.

We adapted the basic quantum information interfaces in [`FQFP/CQM/Qudit`](FQFP/CQM/Qudit)
from [Physlib’s `QuantumInfo` library][quantuminfo]. The core interfaces in
[`FQFP/QuantumProgram`](FQFP/QuantumProgram) come from
[`qedia/quantum-formal-verification`][qfv] and
[Google DeepMind’s `formal-quantum-computation`][fqc].

Several quantum information and algorithm results adapt [AxQMLib][axqm] to
FQFP's existing states, channels, instruments and programs. Each adapted file
records its sources and the upstream revision. For example, the
[depolarizing channel](FQFP/CQM/Qudit/Channel/Depolarizing.lean) combines random
signs with cyclic basis shifts. It scales trace distances by exactly `1 - p`,
where `p` is the probability of replacing the input by the maximally mixed state.
The [amplitude damping channel](FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean)
models decay in a chosen energy basis. Its
[minimum root fidelity](FQFP/CQM/Qudit/Error/AmplitudeDamping.lean) is the square
root of the survival probability, even with an untouched reference.
The [dual-rail code](FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean) encodes one
excitation across two rails. Under independent damping with the same probability
on each rail, a vacuum measurement detects loss without disturbing surviving
codewords or their correlations with a reference.

[Phase damping](FQFP/CQM/Qudit/Channel/PhaseDamping.lean) preserves populations
and multiplies coherences by `√(1 - p)` at scattering probability `p`. A unitary
change of Kraus labels gives a random Z flip with probability `(1 - √(1 - p)) / 2`.
Combining it with energy loss gives [qubit relaxation](FQFP/CQM/Qudit/Channel/Relaxation.lean).
For longitudinal rate `r` and pure dephasing rate `d`, the transverse rate is
`r/2 + d`. Successive evolution intervals compose by adding their durations.

[Kraus freedom and Choi rank](FQFP/CQM/Qudit/Channel/KrausRank.lean) explain
when two operator families give the same map. The larger family must be an
isometric mixing of the smaller one. The Choi rank is the minimum number of
Kraus operators and, for a channel, the smallest environment dimension in a
Stinespring dilation.

The [quantum Fano inequality](FQFP/CQM/Qudit/Entropy/VonNeumann/Fano.lean)
bounds entropy exchange using entanglement fidelity. A minimal purification
reduces the joint dimension from `d²` to `d × rank(ρ)`. For a channel followed by
a [recovery operation](FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean), the
round-trip fidelity gives a lower bound on the channel's quantum capacity in
qubits per use. At fidelity one, the entropy added by the channel equals the
entropy exchanged during recovery.

[axqm]: https://github.com/Axiomatic-AI/AxQMLib/tree/1bc3602193961227cad4f5fd3ae794fb584c05b6
[cqm]: https://www.cs.ox.ac.uk/files/7051/notes.pdf
[childs]: https://arxiv.org/abs/1912.08854
[bch]: https://github.com/Jue-Xu/Lean-BCH
[trotter]: https://github.com/Jue-Xu/Lean-Trotter
[trotterzoo]: https://github.com/BryceT233/TrotterZoo
[trotterzoo-paper]: https://arxiv.org/abs/2611.27359
[trotter-catalog]: https://brycet233.github.io/TrotterZoo/
[quantuminfo]: https://github.com/leanprover-community/physlib/tree/master/QuantumInfo
[qfv]: https://github.com/qedia/quantum-formal-verification
[fqc]: https://github.com/google-deepmind/formal-quantum-computation/tree/main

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
