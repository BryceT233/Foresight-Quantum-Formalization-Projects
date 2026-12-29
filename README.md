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

We adapted the basic quantum information interfaces in [`FQFP/CQM/Qudit`](FQFP/CQM/Qudit)
from [Physlib’s `QuantumInfo` library][quantuminfo]. The core interfaces in
[`FQFP/QuantumProgram`](FQFP/QuantumProgram) come from
[`qedia/quantum-formal-verification`][qfv] and
[Google DeepMind’s `formal-quantum-computation`][fqc].

Several quantum information and algorithm results adapt [AxQMLib][axqm] to
FQFP's existing states, channels, instruments and programs. Each adapted file
records its sources and the upstream revision.

The [CHSH inequality](FQFP/CQM/Qudit/Measurement/CHSH.lean) bounds the
absolute correlation sum by `2√2` for two sign measurements per party, even on
mixed states. A value above `2` certifies entanglement and requires noncommuting
settings on both sides. In the [CHSH game](FQFP/CQM/Qudit/Measurement/CHSHGame.lean)
the players receive independent uniform bits. Their answers must agree unless
both questions are true. A separable state gives a win probability of at most
`3/4`. The [Bell strategy](FQFP/CQM/Qudit/Measurement/BellCHSH.lean) uses the
teleportation resource to attain `(2 + √2)/4`. With one-sided depolarization
these settings beat `3/4` exactly when the replacement probability is below
`1 - √2/2`.

An [unambiguous measurement](FQFP/CQM/Qudit/Measurement/Discrimination.lean)
may return `none`. Every label must sometimes be identified, and a reported
label must always be correct. This is possible exactly when each state's
support extends outside the span of the other supports. For pure states
this means linear independence. The [probability bounds](FQFP/CQM/Qudit/Measurement/DiscriminationBound.lean)
compare a uniform randomized test with any feasible measurement. For two
equally likely inputs, the average success probability is at most one minus
their root fidelity.

The [pretty-good measurement](FQFP/CQM/Qudit/Measurement/EnsembleDecoder.lean)
decodes finite ensembles with arbitrary priors. It uses the
[inverse square root](FQFP/CQM/Qudit/State/Spectral/InverseSqrt.lean) on the
support of the average state, so a singular mixture needs no regularization.
For every positive-prior input it returns a label, which can be wrong.
If another measurement succeeds with average probability `p`, the
[decoder succeeds with probability at least `p²`](FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean).

Every qubit density has a unique point in the
[closed Bloch ball](FQFP/CQM/Qudit/State/BlochCoordinates.lean).
The radius determines purity by `(1 + ‖r‖²)/2`, and
[trace distance](FQFP/CQM/Qudit/Error/Bloch.lean) is half the Euclidean
distance between points. In any finite dimension,
[purity reaches one](FQFP/CQM/Qudit/State/PurityCriterion.lean) exactly for pure states.

The [Bures angle](FQFP/CQM/Qudit/Error/BuresAngle.lean) is the arccosine of
root fidelity. It satisfies the triangle inequality and cannot increase under
a quantum channel. The [worst-case angular error](FQFP/CQM/Qudit/Error/AngleError.lean)
between two channels is attained on a common input whenever the input state
space is nonempty. For a sequence of channels, add the initial angle and the
per-step errors, cap the sum at `π/2` and take its sine to bound the final
trace distance. The system dimension may change at each step.

[Cloning a mixture](FQFP/CQM/Qudit/Channel/CloningError.lean) reveals the
difference between correct marginals and independent copies. A channel that
copies two perfectly distinguishable states broadcasts every mixture of them.
At equal weights the joint output is at trace distance `1/2` from independent
copies. Even allowing errors on the two states, every channel in dimension
at least two has joint cloning error at least `1/4` on some input.

[Information gain implies disturbance](FQFP/CQM/Qudit/Channel/InformationDisturbance.lean)
for two nonorthogonal pure signals. If a channel preserves both signal
marginals, its probe has the same density in both cases. In particular,
any measurement outcome with different probabilities certifies a change
to at least one signal after discarding the record.
The [mixed-state example](audit/QuantumInformation.lean#L570) shows why
purity matters. A channel can preserve a basis state and its equal mixture
with the other basis state while leaving distinct probe records.

Every quantum channel on a nonzero system has a
[stationary state](FQFP/CQM/Qudit/Channel/FixedPoint.lean). Pairwise commuting
channels share one. If a channel strictly decreases trace distance between
distinct states, its stationary state is unique.
[Mixing a channel with replacement](FQFP/CQM/Qudit/Channel/Mixing.lean) gives
an explicit convergence rate. If each step prepares a fixed state with
probability `p > 0` and otherwise applies the channel, every input is within
trace distance `(1 - p)^n` of the unique stationary state after `n` steps.

The [bit-flip channel](FQFP/CQM/Qudit/Channel/BitFlip.lean) preserves every
mixture of the two X eigenstates. When the flip probability `p` is at most
`1/2`, measuring X with probability `2p` and discarding the outcome implements
the same channel. For every `0 < p < 1`, repeated flips converge to the input
dephased in the X basis. Each step multiplies the trace distance to that
state by `|1 - 2p|`.

The [depolarizing channel](FQFP/CQM/Qudit/Channel/Depolarizing.lean) combines random
signs with cyclic basis shifts. It scales trace distances by exactly `1 - p`,
where `p` is the probability of replacing the input by the maximally mixed state.

The [amplitude damping channel](FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean)
models decay in a chosen energy basis. Its
[minimum root fidelity](FQFP/CQM/Qudit/Error/AmplitudeDamping.lean) is the square
root of the survival probability, even with an untouched reference.
The corresponding worst-case angle relative to the identity is
`arccos √(1 - γ)`, with or without a reference.
For a single qubit in the computational basis, the
[optimal trace-distance factor](FQFP/CQM/Qudit/Error/AmplitudeDampingDistance.lean)
is `√(1 - γ)` at decay probability `γ`. Opposite points on the equator attain it.
When `γ > 0`, repeated damping takes every initial qubit to the ground state in the limit.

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

For a fixed input, a unitary change of Kraus labels can concentrate the
[entanglement fidelity](FQFP/CQM/Qudit/Error/EntanglementFidelity.lean)
in any one branch. The other Kraus operators have zero expectation on that
input. This gives a lower bound on the
[average squared fidelity](FQFP/CQM/Qudit/Error/EnsembleFidelity.lean)
of every ensemble with that input as its mixture. The average reaches one
exactly when the channel preserves every state emitted with positive probability.
For example, a [phase flip](audit/QuantumInformation.lean#L730) of probability
`p` preserves both basis states. When they are equally likely, the average is
one while the entanglement fidelity of their mixture is `1 - p`.

Testing every pure state in the [support of the input](FQFP/CQM/Qudit/Error/SubspaceFidelity.lean)
also tests superpositions. If each loses at most `η` in squared fidelity, the
entanglement infidelity is at most `3η/2`. The same bound holds for every joint
state with that input as its signal marginal and an untouched reference.
The factor is sharp. A [depolarizing channel](FQFP/CQM/Qudit/Error/Depolarizing.lean)
with replacement probability `p` has entanglement fidelity `1 - p + p Tr(ρ²)/d`
in dimension `d`. On a qubit the loss is `p/2` for every pure input and `3p/4`
for a purification of the maximally mixed input.

The [Kraus variance formula](FQFP/CQM/Qudit/Error/KrausVariance.lean) splits
entanglement infidelity into a sum of nonnegative terms. Each term vanishes
exactly when that Kraus operator acts as a scalar on the input support.
For a [self-adjoint observable](FQFP/CQM/Qudit/Measurement/Observable.lean),
the same criterion says that every vector in the support belongs to the
eigenspace of the mean.

This gives a [single test for error correction](FQFP/CQM/Qudit/ErrorCorrection/Fidelity.lean).
Purify a full-support logical state, encode the logical half and leave the
reference untouched. A fixed recovery reverses the noise on the entire code
exactly when it restores this joint state. For a maximally mixed logical input
of dimension `d`, a test loss of `ε` bounds the loss on every encoded joint
input by `dε`. Both losses use one minus squared fidelity.

Above the source entropy in bits, a single
[Schumacher code](FQFP/CQM/Qudit/Channel/Compression.lean) for each sufficiently
large block meets the requested average fidelity for all such decompositions
of the block density.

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
