# Quantum information statement index

This index links each scope to its independent Lean proof and the library
results used in the proof. See [signature levels](README.md#signature-levels)
for the coordinate checks. Edit [quantum.json](quantum.json) and
[regenerate the index](README.md#quantum-information).

## Alberti's fidelity formula · Nielsen and Chuang, Problem 9.1, Eq. (9.145)

Use root fidelity F(ρ,σ) = ‖√ρ √σ‖₁. Write I(ρ,σ) for the infimum of tr(ρP) tr(σP⁻¹) over positive definite P.

**refuted** — The printed identity F(ρ,σ) = I(ρ,σ) fails. A maximally mixed qubit paired with a pure qubit gives I = 1/2 and F = √(1/2).

- Statement (concrete) [`albertiOriginal`](../audit/Alberti.lean#L29)
- Proof (concrete) [`refutesAlbertiOriginal`](../audit/Alberti.lean#L37)
- Library (concrete) [`exists_sInf_lt_fidelity`](../FQFP/CQM/Qudit/Error/Alberti.lean#L196)

**corrected** — F(ρ,σ)² = I(ρ,σ) for all finite-dimensional density operators, including singular states and noncommuting pairs.

- Statement (concrete) [`albertiCorrected`](../audit/Alberti.lean#L33)
- Proof (concrete) [`provesAlbertiCorrected`](../audit/Alberti.lean#L42)
- Library (concrete) [`fidelity_sq_eq_sInf`](../FQFP/CQM/Qudit/Error/Alberti.lean#L189)

## Teleportation by local operations and classical communication

Alice and Bob share one Bell pair before the protocol. Alice sends one of four classical labels to Bob.

**proved** — For every input qubit state, each label occurs with probability 1/4 and the corrected state on Bob's side equals the input on every branch.

- Proof (physical) [`teleportationByLocalOperations`](../audit/Entanglement.lean#L61)
- Library (physical) [`probability_teleportationLOCC`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L92)
- Library (physical) [`teleportationLOCC_transforms`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L114)

## Teleportation with an untouched reference

The shared Bell pair is supplied before the local operations. The measurement record and Alice's empty register are discarded.

**proved** — The resulting channel preserves the entire joint state of a qubit and any finite reference.

- Proof (physical) [`teleportationPreservesReference`](../audit/Entanglement.lean#L71)
- Library (physical) [`teleportationLOCC_tensor_map`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L148)

## Teleportation with the classical record

Supply the Bell pair, remove Alice's empty register and encode the complete transcript in four orthogonal states.

**proved** — The local protocol and the teleportation program give the same joint channel to the message register and Bob's output.

- Proof (concrete) [`teleportationWithRecord`](../audit/Entanglement.lean#L113)
- Library (concrete) [`teleportationLOCC_record_eq_program`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L192)

## Complete classical transcripts of local protocols

Each outcome of the instrument is a full path through a finite adaptive protocol tree.

**proved** — Forgetting the outcome recovers the protocol channel. A postcondition holds exactly when it holds after conditioning on every positive-probability path.

- Proof (physical) [`recordedLocalProtocol`](../audit/Entanglement.lean#L104)
- Library (physical) [`toChannel_toInstrument`](../FQFP/CQM/Qudit/ResourceTheory/LOCCTranscript.lean#L58)
- Library (physical) [`ensures_iff_forall_transcript`](../FQFP/CQM/Qudit/ResourceTheory/LOCCTranscript.lean#L72)

## A zero-probability continuation of a local protocol

Alice's two-outcome instrument reports the first label with certainty on a product input.

**proved** — She can prepare a prescribed local state while leaving Bob's register intact, irrespective of the continuation on the second label.

- Proof (physical) [`zeroWeightLabel`](../audit/Entanglement.lean#L80)
- Library (physical) [`probability_tensorRight`](../FQFP/CQM/Qudit/ResourceTheory/LOCCSeparable.lean#L75)
- Library (physical) [`conditional_tensorRight`](../FQFP/CQM/Qudit/ResourceTheory/LOCCSeparable.lean#L92)

## Preparation without a shared resource

Both parties start with empty registers. The classical transcript is forgotten, so different outcomes may prepare different states.

**proved** — The attainable states are exactly the finite probability mixtures of bipartite product states.

- Proof (physical) [`localPreparation`](../audit/Entanglement.lean#L27)
- Library (physical) [`isSeparable_iff_exists_LOCC_preparation`](../FQFP/CQM/Qudit/ResourceTheory/Entanglement.lean#L34)
- Library (physical) [`isSeparable_iff_exists_mixture`](../FQFP/CQM/Qudit/State/Composite/Separable.lean#L82)

## Necessity of a resource to prepare the Bell pair

The input may contain classical correlations. The protocol is finite and may change local dimensions.

**proved** — No protocol with a separable input can output the Bell state used in teleportation, even after forgetting the transcript.

- Proof (physical) [`noLocalBellPreparation`](../audit/Entanglement.lean#L48)
- Library (physical) [`isSeparable_map`](../FQFP/CQM/Qudit/ResourceTheory/LOCCSeparable.lean#L165)
- Library (concrete) [`bellDensity_partialTraceRight`](../FQFP/CQM/Qudit/Teleportation/BellDensity.lean#L66)

## Relative entropy of entanglement under local protocols

Relative entropy uses natural logarithms. A deterministic protocol returns the same target state on every branch of positive probability.

**proved** — A finite deterministic LOCC transformation cannot increase the infimum of relative entropy over separable alternatives.

- Proof (physical) [`localProtocolEntanglementBound`](../audit/Entanglement.lean#L37)
- Library (physical) [`relativeEntropyEntanglement_le`](../FQFP/CQM/Qudit/ResourceTheory/Entanglement.lean#L158)

## Global robustness of entanglement

The noise ratio s means an input weight 1/(1+s). The noise state is arbitrary. Forget the classical transcript.

**proved** — A finite LOCC channel cannot increase the infimum of noise ratios needed to make the state separable.

- Proof (physical) [`localRobustnessBound`](../audit/Entanglement.lean#L98)
- Library (physical) [`entanglementRobustness_map_le`](../FQFP/CQM/Qudit/ResourceTheory/Entanglement.lean#L150)

## Spectral majorization and random unitary channels

Compare two density operators on the same finite system. For every k compare the sums of their k largest eigenvalues.

**proved** — The spectrum of the first state is majorized by that of the second exactly when a finite mixture of unitaries maps the second state to the first.

- Proof (concrete) [`spectralMixing`](../audit/Entanglement.lean#L122)
- Library (concrete) [`majorize_iff_exists_randomUnitary`](../FQFP/CQM/Qudit/State/Majorization.lean#L146)
- Library (physical) [`majorize_iff_forall_largestKSum`](../FQFP/Analysis/Convex/Majorization.lean#L112)

## Pure-state LOCC conversion · Nielsen and Chuang, Theorem 12.15

Local dimensions may change. A finite protocol must return the target on every path of positive probability. Pad the squared Schmidt coefficients with zeros to a common length.

**proved** — A deterministic conversion exists exactly when, for every k, the sum of the k largest squared Schmidt coefficients of the input is at most that of the target.

- Proof (concrete) [`pureStateConversion`](../audit/Entanglement.lean#L135)
- Library (concrete) [`loccConvertible_iff_largestKSum_schmidt`](../FQFP/CQM/Qudit/ResourceTheory/SchmidtMajorization.lean#L86)
- Library (concrete) [`loccConvertible_iff_majorize_schmidt`](../FQFP/CQM/Qudit/ResourceTheory/SchmidtMajorization.lean#L76)

## Finite partial sum test for a pure output

Discard the classical record. Each partial sum counts any missing squared Schmidt coefficients as zeros.

**proved** — A finite local protocol channel maps the pure input to the pure target exactly when the partial sum inequalities hold for k strictly below the target Schmidt rank.

- Proof (physical) [`finiteSchmidtTest`](../audit/Entanglement.lean#L145)
- Library (physical) [`loccConvertible_iff_forall_lt_schmidtRank`](../FQFP/CQM/Qudit/ResourceTheory/SchmidtMajorization.lean#L63)
- Library (physical) [`transforms_pure_iff_map_eq`](../FQFP/CQM/Qudit/ResourceTheory/LOCCTranscript.lean#L105)

## Entanglement catalysis with a shared qubit pair

The input and target have squared Schmidt weights (2/5, 2/5, 1/10, 1/10) and (1/2, 1/4, 1/4, 0). The catalyst has weights (3/5, 2/5).

**proved** — The deterministic conversion is impossible alone. With the borrowed pair, a finite local protocol produces the target and returns the pair in a product with it on every possible path.

- Proof (physical) [`entanglementCatalysis`](../audit/Entanglement.lean#L153)
- Library (physical) [`not_loccConvertible`](../FQFP/CQM/Qudit/ResourceTheory/Catalysis.lean#L126)
- Library (physical) [`loccConvertible_bipartiteTensor`](../FQFP/CQM/Qudit/ResourceTheory/Catalysis.lean#L132)

## Preservation of separability under deterministic local conversion

Consider deterministic conversions using finitely many local operations and classical messages.

**proved** — A separable input must have a separable target. This necessary condition applies to mixed states as well.

- Proof (physical) [`localProtocolPreservesSeparable`](../audit/Entanglement.lean#L20)
- Library (physical) [`isSeparable`](../FQFP/CQM/Qudit/ResourceTheory/LOCCSeparable.lean#L170)

## Product-state capacity · Nielsen and Chuang, Theorem 12.8

Rates are in nats per use. The encoder prepares product states, and a joint measurement may report failure.

**proved** — The supremum of rates with vanishing maximum decoding error equals the supremum of single-use Holevo information over finite input ensembles.

- Proof (physical) [`productInputCapacity`](../audit/QuantumInformation.lean#L25)
- Library (physical) [`productStateCapacity_eq_holevoChi`](../FQFP/CQM/Qudit/Channel/Capacity/ProductStateCapacity.lean#L89)

## Reliable communication below the Holevo information

At length n the message count is ⌈exp(nR)⌉. Error is the maximum over messages.

**proved** — For a fixed finite input ensemble, every nonnegative rate R strictly below its output Holevo information is achievable.

- Proof (physical) [`reliableProductInputs`](../audit/QuantumInformation.lean#L37)
- Library (physical) [`achievesProductStateRate_of_lt_holevoChi`](../FQFP/CQM/Qudit/Channel/Capacity/ProductStateCapacity.lean#L79)

## Comparison of measurements on different systems

Total variation is half the sum of absolute differences. Trace distance uses half the trace norm.

**proved** — For finite outcomes, the distance of the two output distributions is bounded by the trace distance after mapping both states into one system, plus the two sums of effect errors divided by two.

- Proof (concrete) [`measurementTotalVariation`](../audit/Measurement.lean#L43)
- Library (concrete) [`sum_abs_probability_sub_div_two_le_of_pullback`](../FQFP/CQM/Qudit/Error/MeasurementComparison.lean#L109)

## A normalized limit of measurement distributions

For sufficiently large n, compare level n to each subsequent system through a common channel output. Per-outcome error budgets tend to zero.

**proved** — A single probability distribution is the pointwise limit. Eventually each outcome probability differs from its limit by at most the budget for that level.

- Proof (concrete) [`measurementLimit`](../audit/Measurement.lean#L53)
- Library (concrete) [`exists_probability_limit_of_pullback`](../FQFP/CQM/Qudit/Error/MeasurementComparison.lean#L159)

## Pulling a measurement back after qudit evolution

Both the qudit evolution and the embedding in the ambient Hilbert space are isometries.

**proved** — Measuring the evolved qudit with the pulled-back measurement reproduces each ambient outcome probability under the composite isometry.

- Proof (concrete) [`embeddedQuditReadout`](../audit/Measurement.lean#L33)
- Library (concrete) [`probability_comapQudit`](../FQFP/CQM/NormalState/Finite.lean#L108)
- Library (concrete) [`toNormalState_map`](../FQFP/CQM/NormalState/Finite.lean#L54)

## One qudit approximation for every finite measurement

Fix a normal state on a small complex Hilbert space and a positive tolerance. Use half the sum of absolute differences for total variation.

**proved** — There is a single embedded qudit state whose outcome distribution lies within the tolerance for every finite measurement on the ambient space.

- Proof (concrete) [`finiteStateMeasurementApproximation`](../audit/Measurement.lean#L68)
- Library (concrete) [`exists_qudit_approximation`](../FQFP/CQM/NormalState/Finite.lean#L136)
- Library (physical) [`sum_abs_probability_sub_div_two_le_traceDistance`](../FQFP/CQM/NormalState/Measurement.lean#L154)

## Trace distance for a commuting cutoff

Project onto a closed subspace with positive retained probability. The projection commutes with the density operator.

**proved** — Half the trace norm of the difference from the normalized projected block equals the discarded probability.

- Proof (concrete) [`commutingCutoffDistance`](../audit/Measurement.lean#L79)
- Library (concrete) [`traceDistance_truncate_eq`](../FQFP/CQM/NormalState/Compression.lean#L146)

## Uniform approximation of discrete spectral dynamics

Fix a lower-bounded energy basis, a normal input state and a positive tolerance.

**proved** — One finite subspace, a state on it and a family of isometries approximate the output distributions within the tolerance for every real time and every finite measurement.

- Proof (concrete) [`uniformSpectralSimulation`](../audit/Measurement.lean#L90)
- Library (concrete) [`eventually_evolve_lt`](../FQFP/CQM/NormalState/Gibbs.lean#L162)
- Library (physical) [`sum_abs_probability_sub_div_two_le_traceDistance`](../FQFP/CQM/NormalState/Measurement.lean#L154)

## Trace distance to the thermal oscillator simulation

Use the number basis on ℓ² with positive gap Δ, inverse temperature β > 0 and the first N > 0 levels.

**proved** — At every real time the evolved finite state has trace distance exp(−β Δ N) from the stationary infinite thermal state.

- Proof (concrete) [`oscillatorThermalTail`](../audit/Measurement.lean#L106)
- Library (concrete) [`traceDistance_simulated`](../FQFP/CQM/NormalState/Oscillator.lean#L88)

## Extending a qudit measurement by an isometry

Embed the qudit in a complex Hilbert space and give the orthogonal complement its own outcome.

**proved** — Every embedded state preserves the probabilities of all original outcomes and gives the extra outcome probability zero.

- Proof (concrete) [`extendedQuditReadout`](../audit/Measurement.lean#L118)
- Library (concrete) [`probability_toNormalPOVM_extend_map`](../FQFP/CQM/NormalState/FiniteMeasurement.lean#L36)

## Postselection on a retained subspace

Extend a finite-outcome measurement on a closed subspace. The retained probability p is the trace of the projected state.

**proved** — The extra outcome has probability 1 − p. At p = 0 every other outcome has probability zero. For p > 0 their conditional law equals the measurement law on the normalized compression.

- Proof (concrete) [`cutoffReadout`](../audit/Measurement.lean#L129)
- Library (physical) [`probability_extend_subtype_none`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L137)
- Library (physical) [`sum_probability_extend_subtype_some`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L144)
- Library (physical) [`probability_extend_subtype_some_of_retained_eq_zero`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L151)
- Library (physical) [`probability_extend_subtype_some_div_retained`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L171)

## Measuring the thermal tail of the harmonic oscillator

On ℓ² take positive gap Δ, inverse temperature β > 0 and the first N > 0 levels. Extend any finite measurement on those levels by one failure outcome.

**proved** — At every real time, both the thermal failure probability and the total variation distance from the finite simulation equal exp(−β Δ N).

- Proof (concrete) [`oscillatorMeasuredThermalTail`](../audit/Measurement.lean#L146)
- Library (concrete) [`probability_extend_none_thermal`](../FQFP/CQM/NormalState/OscillatorMeasurement.lean#L27)
- Library (concrete) [`totalVariation_extend_simulated`](../FQFP/CQM/NormalState/OscillatorMeasurement.lean#L40)

## Pauli readout of two-qubit channels

Nine local Pauli settings give four joint outcomes each. The probabilities are exact.

**proved** — Two channels with two-qubit outputs agree if every pure input gives identical output distributions for every setting.

- Proof (physical) [`twoQubitOutputTomography`](../audit/Measurement.lean#L24)
- Library (physical) [`channel_ext_readout`](../FQFP/QuantumProgram/Circuit/PauliString/Readout.lean#L135)

## Finite process tomography on qubit registers

Use exact joint probabilities for 3^n local Pauli settings. This counts experimental settings, not samples.

**proved** — A single family of 4^m pure preparations distinguishes every pair of channels from m to n qubits, including empty registers.

- Proof (physical) [`finiteProcessTomography`](../audit/Measurement.lean#L159)
- Library (physical) [`exists_process_tomography`](../FQFP/QuantumProgram/Circuit/PauliString/Readout.lean#L169)

## Conjugation on Pauli generators · Nielsen and Chuang, Exercise 10.38

Compare U P U† and V P V† for X and Z on each wire, including signs. Equality of operators retains global phase.

**refuted** — On two qubits a phase of π preserves every generator image while changing the operator.

- Statement (concrete) [`generatorOriginal`](../audit/Pauli.lean#L47)
- Proof (concrete) [`refutesGeneratorOriginal`](../audit/Pauli.lean#L56)
- Library (concrete) [`exists_agreeOnPauliGenerators_ne`](../FQFP/QuantumProgram/Circuit/PauliString/Equivalence.lean#L73)

**corrected** — For any number of wires, agreement on the generators determines the unitary up to a single global phase.

- Statement (concrete) [`generatorCorrected`](../audit/Pauli.lean#L51)
- Proof (concrete) [`provesGeneratorCorrected`](../audit/Pauli.lean#L68)
- Library (concrete) [`exists_phase`](../FQFP/QuantumProgram/Circuit/PauliString/Equivalence.lean#L66)

## Measuring a self-adjoint involution · Nielsen and Chuang, §10.5.3

False reports +1 and true reports −1. The input density is supported in the +1 space of a self-adjoint stabilizer.

**proved** — An anticommuting check gives each bit probability 1/2. A commuting check preserves the stabilizer on both unnormalized branches.

- Proof (concrete) [`signCheck`](../audit/Pauli.lean#L31)
- Library (concrete) [`probability_signMeasurement_of_anticommute`](../FQFP/CQM/Qudit/Measurement/Involution.lean#L139)
- Library (concrete) [`stabilizes_signInstrument_branch`](../FQFP/CQM/Qudit/Measurement/Involution.lean#L146)

## Sequential readout of commuting checks

False selects +1 and true selects −1. The checks are self-adjoint involutions and may be redundant.

**proved** — For every nonempty family the joint Lüders update agrees branch by branch with the first sign measurement followed by the remaining joint measurement, including zero-weight branches.

- Proof (concrete) [`jointSignReadout`](../audit/Pauli.lean#L118)
- Library (concrete) [`jointInstrument_succ`](../FQFP/CQM/Qudit/Measurement/Commuting.lean#L157)

## Stabilizer dimensions · Nielsen and Chuang, Proposition 10.5

Use phase-free Pauli words with independent binary check rows. The all-positive sector is the code space.

**proved** — For m commuting checks on n qubits, every simultaneous signed eigenspace has dimension d satisfying d · 2^m = 2^n.

- Proof (concrete) [`stabilizerSectorDimension`](../audit/Pauli.lean#L107)
- Library (concrete) [`range_syndromeProjector`](../FQFP/QuantumProgram/Circuit/PauliString/Stabilizer.lean#L129)
- Library (concrete) [`finrank_range_syndromeProjector_mul`](../FQFP/QuantumProgram/Circuit/PauliString/Stabilizer.lean#L141)

## Spectral mixing under unital channels

The channel acts on one finite system and preserves the identity operator. Use natural logarithms.

**proved** — For each input, the sum of the k largest eigenvalues cannot increase for any k, and von Neumann entropy cannot decrease.

- Proof (concrete) [`unitalMixing`](../audit/Pauli.lean#L96)
- Library (physical) [`majorize_map`](../FQFP/CQM/Qudit/Channel/MixedUnitary.lean#L143)
- Library (physical) [`vonNeumannEntropy_le_map`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Unital.lean#L27)

## Unread projective measurements · Nielsen and Chuang, Exercise 11.20

Forget the outcome of a finite Lüders measurement by orthogonal projections. Use natural logarithms.

**proved** — One finite unitary ensemble realizes the channel on every operator. Each output spectrum is majorized by the input spectrum, and von Neumann entropy cannot decrease.

- Proof (concrete) [`projectiveMixing`](../audit/Pauli.lean#L78)
- Library (physical) [`isRandomUnitary_luders_toChannel`](../FQFP/CQM/Qudit/Measurement/RandomUnitary.lean#L127)
- Library (physical) [`majorize_map`](../FQFP/CQM/Qudit/Channel/MixedUnitary.lean#L175)
- Library (physical) [`vonNeumannEntropy_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Unital.lean#L38)

## Knill–Laflamme error correction

The code projector P is the range projection of an isometric encoder. The noise has a finite trace-preserving Kraus family E.

**proved** — There is a positive semidefinite matrix α with P Eᵢ† Eⱼ P = αᵢⱼ P exactly when a recovery channel restores the encoding as a channel on the logical system.

- Proof (concrete) [`errorCorrectionCriterion`](../audit/ErrorCorrection.lean#L21)
- Library (concrete) [`knillLaflamme_iff_projector`](../FQFP/CQM/Qudit/ErrorCorrection/Projector.lean#L56)
- Library (concrete) [`knillLaflamme_iff_exists_correcting_channel`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L128)

## Error correction on a logical subsystem

Encode the logical and gauge systems together. The logical space is nonzero and the noise has a finite trace-preserving Kraus family.

**proved** — A decoder recovers exactly the logical marginal for every joint input if and only if all compressed error products have the form I ⊗ Bᵢⱼ with Bᵢⱼ acting only on the gauge.

- Proof (concrete) [`subsystemCriterion`](../audit/ErrorCorrection.lean#L32)
- Library (concrete) [`subsystemKnillLaflamme_iff_exists_decoder`](../FQFP/CQM/Qudit/ErrorCorrection/Subsystem.lean#L225)

## Recovering a logical subsystem with a reference

Tensor the entire encoding, noise and decoding process with the identity on an arbitrary finite reference.

**proved** — A correct decoder returns precisely the input with the gauge traced out, including the correlations between the logical subsystem and the reference.

- Proof (physical) [`subsystemWithReference`](../audit/ErrorCorrection.lean#L43)
- Library (physical) [`map_tensor_id`](../FQFP/CQM/Qudit/ErrorCorrection/Subsystem.lean#L42)

## Parallel correction of independent noise

Each code admits its own recovery for its noise channel. The joint noise channel is the tensor product of the two channels.

**proved** — Tensoring the two recoveries restores the joint encoding as a channel, even on entangled logical inputs.

- Proof (physical) [`parallelRecovery`](../audit/ErrorCorrection.lean#L54)
- Library (physical) [`tensor`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L64)

## A single recovery for the error span

The original error family satisfies the Knill–Laflamme equations. No normalization or linear independence of that family is assumed.

**proved** — One channel corrects every trace-preserving noise process with a finite Kraus family drawn from the complex span of these errors.

- Proof (concrete) [`commonRecovery`](../audit/ErrorCorrection.lean#L63)
- Library (concrete) [`exists_correcting_channel_of_mem_span`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L145)

## Linear recombination without trace preservation

Each product of a recovery branch and an error is scalar on the code. Allow any finite set of complex linear combinations of the errors.

**proved** — On all logical input operators, noise followed by the same recovery gives a single nonnegative multiple of the encoding. The factor may be zero.

- Proof (concrete) [`unnormalizedCorrection`](../audit/ErrorCorrection.lean#L72)
- Library (concrete) [`linearCombination`](../FQFP/CQM/Qudit/ErrorCorrection/Basic.lean#L73)
- Library (concrete) [`exists_nonneg_smul`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L102)

## Independence of the syndrome from the logical state

Measure a projective syndrome and apply its unitary correction. Assume that discarding the syndrome recovers the encoding exactly.

**proved** — The joint output is the product of the encoded state and a classical record whose distribution is independent of the logical input.

- Proof (physical) [`syndromeIndependence`](../audit/ErrorCorrection.lean#L84)
- Library (physical) [`recorded_eq_tensor`](../FQFP/QuantumProgram/Circuit/Syndrome.lean#L61)

## Three-qubit repetition code

The encoder maps each logical basis state to the threefold repetition of its bit.

**proved** — The identity and the three single-site X operators satisfy the Knill–Laflamme conditions together.

- Proof (concrete) [`repetitionCode`](../audit/ErrorCorrection.lean#L95)
- Library (concrete) [`encode_basis`](../FQFP/QuantumProgram/Examples/BitFlipCode.lean#L40)
- Library (concrete) [`error_zero`](../FQFP/QuantumProgram/Examples/BitFlipCode.lean#L52)
- Library (concrete) [`error_succ`](../FQFP/QuantumProgram/Examples/BitFlipCode.lean#L55)
- Library (concrete) [`knillLaflamme`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L55)

## Stabilizers of the repetition code

The checks are Pauli Z products on the adjacent pairs of sites.

**proved** — The two checks commute and their simultaneous +1 eigenspace equals the image of the encoder.

- Proof (concrete) [`bitFlipStabilizers`](../audit/ErrorCorrection.lean#L104)
- Library (concrete) [`commute_stabilizer`](../FQFP/QuantumProgram/Examples/BitFlipStabilizer.lean#L49)
- Library (concrete) [`mem_range_encode_iff`](../FQFP/QuantumProgram/Examples/BitFlipStabilizer.lean#L191)

## Sequential parity measurements

Read the parity of the first pair and then of the second pair. Relabel the two binary outcomes as one of four syndromes.

**proved** — The resulting instrument agrees with the recovery program's measurement, including the state change in every branch.

- Proof (physical) [`bitFlipMeasurement`](../audit/ErrorCorrection.lean#L111)
- Library (physical) [`measure_eq_bind_parities`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L38)

## Identifying each single bit flip

The error label is zero for no flip and one through three for a flip on a specified site.

**proved** — The feedback program restores each encoded qubit state and records the error label with certainty.

- Proof (physical) [`bitFlipRecord`](../audit/ErrorCorrection.lean#L117)
- Library (physical) [`recorded_flip`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L60)

## Correcting coherent combinations with a reference

Each noise branch is in the complex span of the identity and the three single bit flips. The sum of the branches preserves trace.

**proved** — After correction and discarding the syndrome, the joint state of the encoded qubit and any finite reference is restored exactly.

- Proof (concrete) [`bitFlipWithReference`](../audit/ErrorCorrection.lean#L124)
- Library (concrete) [`corrects_span_withReference`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L103)
- Library (physical) [`map_tensor_id`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L70)

## Signed Clifford channel comparison

Both instruction lists lower to X, S, H and CNOT on the same ordered register.

**proved** — The checker returns true exactly for equal channels and false exactly for unequal channels. This comparison ignores a common scalar phase.

- Proof (physical) [`cliffordChannel`](../audit/CliffordCSS.lean#L17)
- Library (physical) [`checkChannel_iff`](../FQFP/QuantumProgram/Circuit/CliffordT/ChannelCheck.lean#L83)

## Relative signs, global phase and unsupported gates

Use one wire in execution order.

**proved** — XZ and ZX implement the same channel. Z differs from the empty circuit by a generator sign. Comparing T with itself returns no answer.

- Proof (physical) [`cliffordBoundaries`](../audit/CliffordCSS.lean#L30)
- Library (physical) [`checkChannel_sound`](../FQFP/QuantumProgram/Circuit/CliffordT/ChannelCheck.lean#L104)

## Four-qubit CSS code space

Pad the two data wires with zero ancillas at positions 0 and 3, then apply the encoding circuit.

**proved** — The encoder range is precisely the simultaneous positive eigenspace of XXXX and ZZZZ.

- Proof (concrete) [`cssSubspace`](../audit/CliffordCSS.lean#L41)
- Library (concrete) [`mem_range_encode_iff`](../FQFP/QuantumProgram/Examples/FourQubitCSS.lean#L186)

## Sequential CSS checks

Measure XXXX followed by ZZZZ, with the negative eigenvalue encoded by true.

**proved** — The two binary instruments give the full four-outcome syndrome instrument used for feedback, including conditional state changes.

- Proof (concrete) [`cssMeasurement`](../audit/CliffordCSS.lean#L49)
- Library (concrete) [`measure_eq_bind`](../FQFP/QuantumProgram/Examples/FourQubitCSS.lean#L241)

## Correction of arbitrary noise at a known site

Fix one of the four wires for the local channel and the recovery. The recovery uses only this location and the measured syndrome.

**proved** — For every single-qubit channel and every input entangled with a reference, discarding the record restores the joint encoded state.

- Proof (physical) [`cssWithReference`](../audit/CliffordCSS.lean#L56)
- Library (physical) [`corrects_local`](../FQFP/QuantumProgram/Examples/FourQubitCSS.lean#L344)
- Library (physical) [`map_tensor_id`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L70)

## Native Toffoli count for multi-controlled X

For k ≥ 3 count the entire emitted list on k controls, a target and one borrowed qubit. Connectivity is unrestricted.

**proved** — All instructions are Toffolis. There are four for k = 3, ten for k = 4 and exactly 8(k − 3) for k ≥ 5, including restoration of the borrowed qubit.

- Proof (physical) [`multiControlCost`](../audit/MultiControl.lean#L17)
- Library (physical) [`borrowedMultiControlledX_toffoli`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L90)
- Library (physical) [`borrowedMultiControlledX_length_eq`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L98)
- Library (physical) [`borrowedMultiControlledX_length`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L105)
- Library (physical) [`borrowedMultiControlledX_length_le`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L112)

## Action of the emitted instructions

Order the wires as k ≥ 3 controls, the target and a borrowed bit of either value.

**proved** — The circuit flips the target exactly when all controls are one. It preserves all other bits and the phase of each basis vector.

- Proof (concrete) [`multiControlBasis`](../audit/MultiControl.lean#L28)
- Library (concrete) [`borrowedMultiControlledX_basis`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L125)

## Coherent borrowing for arbitrary control counts

Take k ≥ 3 controls and an arbitrary joint state of the data, the borrowed qubit and any finite reference.

**proved** — The implemented operator is the lift of the ideal multi-controlled X on the data. Its channel preserves the borrowed qubit and the reference, including their correlations with the data up to the ideal gate.

- Proof (physical) [`multiControlWithReference`](../audit/MultiControl.lean#L47)
- Library (physical) [`borrowedMultiControlledX_correct`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L134)
- Library (physical) [`borrowedMultiControlledX_withReference`](../FQFP/QuantumProgram/Circuit/CliffordT/MultiControl.lean#L150)

## Three-controlled X with a borrowed wire

Count native Toffoli instructions. The five wires hold three controls, the target and a borrowed bit, in that order.

**proved** — Exactly four Toffoli instructions implement the specified circuit. On each basis input the target flips precisely when all controls are one. Every other bit is restored.

- Proof (concrete) [`borrowedGateAction`](../audit/QuantumInformation.lean#L51)
- Library (physical) [`borrowedThreeControlledX_cost`](../FQFP/QuantumProgram/Circuit/CliffordT/BorrowedAncilla.lean#L63)
- Library (physical) [`borrowedThreeControlledX_correct`](../FQFP/QuantumProgram/Circuit/CliffordT/BorrowedAncilla.lean#L69)

## Adaptive Clifford measurement records

Start in the all-zero state. True is the minus outcome. Use a uniform tape at least as long as the maximum path. Charge n + 1 units per row operation, excluding rational arithmetic and classical control.

**proved** — The sampled record distribution and exact evaluator agree with the physical branch traces. Every nonzero normalized branch is fixed by all output stabilizers. Charged work is at most 5 times the circuit height times (n + 1) squared.

- Proof (concrete) [`adaptiveClifford`](../audit/CliffordCSS.lean#L68)
- Library (concrete) [`sample_probability`](../FQFP/QuantumProgram/Circuit/CliffordT/Sampling.lean#L196)
- Library (concrete) [`probability`](../FQFP/QuantumProgram/Circuit/CliffordT/Simulator.lean#L169)
- Library (concrete) [`conditional`](../FQFP/QuantumProgram/Circuit/CliffordT/Simulator.lean#L175)
- Library (concrete) [`sample_work`](../FQFP/QuantumProgram/Circuit/CliffordT/Sampling.lean#L92)
- Library (concrete) [`run_width_work`](../FQFP/QuantumProgram/Circuit/CliffordT/Simulator.lean#L203)

## Adaptive sampling with a limited bit tape

Reserve one independent uniform bit per measurement. Tape exhaustion returns no record and contributes zero to all record indicators.

**proved** — Every transcript fitting the tape has its physical probability, even when other paths require more bits. On success the sampler and evaluator charge the same row work.

- Proof (concrete) [`checkedClifford`](../audit/CliffordCSS.lean#L96)
- Library (concrete) [`sample?_probability`](../FQFP/QuantumProgram/Circuit/CliffordT/Sampling.lean#L179)
- Library (concrete) [`sample?_work`](../FQFP/QuantumProgram/Circuit/CliffordT/Sampling.lean#L158)

## Readout error and native Pauli circuit length

Use half the sum of absolute probability differences for total variation. Count scalar phases in length.

**proved** — The very same Trotter gate list meets the tolerance on every finite readout and has the exact support-dependent instruction count.

- Proof (concrete) [`pauliCompilation`](../audit/Pauli.lean#L131)
- Library (concrete) [`trotterGates_guarantees`](../FQFP/QuantumProgram/Circuit/PauliString/Guarantees.lean#L74)
- Library (concrete) [`readout`](../FQFP/QuantumProgram/Circuit/PauliString/Guarantees.lean#L40)

## Relative phase accumulation survives channel comparison

Use the full diamond norm. Repeat a single-wire phase gate k times with angle pi divided by k.

**proved** — For every positive repetition count the diamond distance to the empty circuit is at least two.

- Proof (concrete) [`relativePhaseWitness`](../audit/Pauli.lean#L153)
- Library (concrete) [`replicate_phase_diamond_mem_Icc`](../FQFP/QuantumProgram/Circuit/Parametric/RelativePhase.lean#L108)

## Coherent return of the borrowed wire

Equality is exact, including phase, for an arbitrary finite-dimensional reference.

**proved** — Even on a joint input entangled with the reference, the four-gate circuit acts as the specified operation on the data and the identity elsewhere.

- Proof (concrete) [`borrowedGateWithReference`](../audit/QuantumInformation.lean#L67)
- Library (concrete) [`withReference`](../FQFP/QuantumProgram/Logic/Register/BorrowedAncilla.lean#L52)

## Depolarizing noise · Nielsen and Chuang, Exercises 8.18, 8.19 and 9.12

The replacement probability p lies in [0, 1]. In dimension d the replacement term on an operator A is p tr(A) I/d.

**proved** — One finite random unitary channel realizes the formula on all operators. For any joint input the replacement branch preserves the reference marginal and removes correlations. Trace distances on the noisy system scale by 1 − p and no natural trace power increases.

- Proof (concrete) [`depolarizingNoise`](../audit/QuantumInformation.lean#L76)
- Library (concrete) [`isRandomUnitary_depolarizing`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L130)
- Library (concrete) [`depolarizing_apply`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L135)
- Library (concrete) [`map_depolarizing_tensor_id`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L196)
- Library (concrete) [`traceDistance_depolarizing`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L179)
- Library (concrete) [`trace_pow_depolarizing_le`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L231)

## Amplitude damping and its environment · Nielsen and Chuang, Exercises 8.22 and 8.29

The energy basis lists the ground level first. The excited level decays with probability γ in [0, 1].

**proved** — The ground population gains γ times the excited population and both coherences scale by √(1 − γ). The channel is unital exactly at zero, degradable exactly for γ ≤ 1/2 and antidegradable exactly for γ ≥ 1/2.

- Proof (concrete) [`amplitudeDampingOrder`](../audit/QuantumInformation.lean#L96)
- Library (concrete) [`toMatrix_amplitudeDamping`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L73)
- Library (concrete) [`isUnital_amplitudeDamping_iff`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L114)
- Library (concrete) [`isDegradable_amplitudeDamping_iff`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L228)
- Library (concrete) [`isAntidegradable_amplitudeDamping_iff`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L236)

## Worst-case fidelity of amplitude damping · Nielsen and Chuang, Exercise 10.13

Use root fidelity and a decay probability γ in [0, 1]. Only the two-level system undergoes damping.

**proved** — The excited state attains the pure-input minimum √(1 − γ). The minimum over joint density states with any positive-dimensional finite reference is the same.

- Proof (concrete) [`amplitudeDampingMinimum`](../audit/QuantumInformation.lean#L113)
- Library (concrete) [`fidelity_amplitudeDamping_excited`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L114)
- Library (concrete) [`le_fidelity_amplitudeDamping`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L98)
- Library (concrete) [`isLeast_fidelity_amplitudeDamping_tensor_id`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L130)

## Loss detection in a dual-rail qubit · Nielsen and Chuang, Exercise 8.23

Encode the logical basis as |01⟩ and |10⟩. The two rails undergo independent amplitude damping with equal loss probability γ in [0, 1].

**refuted** — Using the coherent sum in Eq. (8.115) as a single loss operator fails to preserve trace on the code for every positive γ. Complete damping already contradicts the proposed channel equality.

- Statement (concrete) [`dualRailOriginal`](../audit/QuantumInformation.lean#L134)
- Proof (concrete) [`refutesDualRailOriginal`](../audit/QuantumInformation.lean#L145)
- Library (concrete) [`not_tracePreserving_combined_dualRailLoss`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L167)

**corrected** — The vacuum test detects loss with probability γ and leaves the reference marginal intact. Acceptance preserves the entire encoded joint state with weight 1 − γ. No deterministic recovery corrects all logical states at positive γ.

- Statement (concrete) [`dualRailCorrected`](../audit/QuantumInformation.lean#L154)
- Proof (concrete) [`provesDualRailCorrected`](../audit/QuantumInformation.lean#L174)
- Library (concrete) [`dualRail_basis`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L53)
- Library (concrete) [`map_dualRailDamping_tensor_id`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L150)
- Library (concrete) [`dualRailDetector_branch`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L217)
- Library (concrete) [`not_corrects_dualRail`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L182)

## Phase damping as a random phase flip · Nielsen and Chuang, Exercises 8.27 and 8.29

The scattering probability is p in [0, 1]. The Z flip has probability (1 − √(1 − p)) / 2.

**proved** — A unitary change of Kraus labels relates the two families. Both implement the same unital channel, which preserves the diagonal and scales off-diagonal entries by √(1 − p).

- Proof (concrete) [`phaseDampingRepresentations`](../audit/QuantumInformation.lean#L184)
- Library (concrete) [`kraus_eq_of_isometry`](../FQFP/CQM/Qudit/Channel/KrausMixing.lean#L34)
- Library (concrete) [`phaseDampingMixing_unitary`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L121)
- Library (concrete) [`phaseDampingKraus_eq_mix`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L138)
- Library (concrete) [`isRandomUnitary_phaseDamping`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L181)
- Library (concrete) [`toMatrix_phaseDamping`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L65)

## Transverse and longitudinal relaxation rates · Nielsen and Chuang, Exercise 8.30

Rates are negative natural logarithms of the respective decay factors per unit step. Energy loss γ and scattering p lie in [0, 1), so both rates are finite.

**refuted** — The printed upper bound Γ₂ ≤ Γ₁/2 fails for γ = p = 1/2.

- Statement (physical) [`relaxationOriginal`](../audit/QuantumInformation.lean#L212)
- Proof (physical) [`refutesRelaxationOriginal`](../audit/QuantumInformation.lean#L217)
- Library (physical) [`half_longitudinalRate_lt`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L92)

**corrected** — Γ₂ = Γ₁/2 + Γφ ≥ Γ₁/2, strictly for p > 0. For γ > 0 the reciprocal times satisfy T₂ ≤ 2 T₁.

- Statement (physical) [`relaxationCorrected`](../audit/QuantumInformation.lean#L225)
- Proof (physical) [`provesRelaxationCorrected`](../audit/QuantumInformation.lean#L233)
- Library (physical) [`transverseRate_eq`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L76)
- Library (physical) [`half_longitudinalRate_le`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L85)
- Library (physical) [`half_longitudinalRate_lt`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L92)
- Library (physical) [`transverseTime_le`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L101)

## Qubit relaxation over successive time intervals · Nielsen and Chuang, Eq. (7.144)

The equilibrium state is the ground state. The longitudinal rate r, pure dephasing rate d and elapsed time t are nonnegative.

**proved** — A family of channels starts at the identity and composes by adding times. The excited population decays by exp(−rt) and both coherences decay by exp(−(r/2 + d)t).

- Proof (concrete) [`relaxationDynamics`](../audit/QuantumInformation.lean#L238)
- Library (concrete) [`relaxation_zero`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L139)
- Library (concrete) [`relaxation_add`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L143)
- Library (concrete) [`toMatrix_relaxation`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L123)

## Kraus freedom · Nielsen and Chuang, Theorem 8.2

The shorter family supplies the columns of the mixing matrix. Both families may contain zero or dependent operators.

**proved** — Two Kraus sums agree on all operators exactly when the larger family is an isometric mixing of the smaller. Input and output systems may differ.

- Proof (concrete) [`krausFreedom`](../audit/QuantumInformation.lean#L250)
- Library (concrete) [`kraus_eq_iff_exists_isometry`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L179)

## Minimum number of Kraus operators

Use the unnormalized Choi operator in any orthonormal input basis. An empty sum represents the zero operation.

**proved** — Every completely positive map has a linearly independent Kraus family of size equal to the Choi rank. No shorter family realizes the map on every operator.

- Proof (concrete) [`leastKrausCount`](../audit/QuantumInformation.lean#L260)
- Library (concrete) [`finrank_range_choi`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L91)
- Library (concrete) [`exists_minimal_kraus`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L143)
- Library (concrete) [`exists_kraus_iff`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L110)

## Minimum Stinespring environment dimension

Dilations use an isometry followed by a right partial trace. The environment ranges over standard systems of every natural dimension.

**proved** — The least environment dimension realizing a channel equals the rank of the Choi operator in any orthonormal input basis.

- Proof (concrete) [`leastEnvironmentDimension`](../audit/QuantumInformation.lean#L276)
- Library (concrete) [`finrank_range_choi`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L91)
- Library (concrete) [`nonempty_dilation_iff`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L207)

## Quantum Fano inequality · Nielsen and Chuang, Theorem 12.9

Entropies are in nats. The entanglement fidelity F is the sum of squared moduli of the Kraus expectations. The dilation may be chosen independently.

**proved** — The environment entropy is at most h(F) + (1 − F) log(m − 1) for both m = d² and m = d rank(ρ). In dimension one the error probability vanishes.

- Proof (concrete) [`quantumFano`](../audit/QuantumInformation.lean#L287)
- Library (concrete) [`entanglementFidelity_eq_sum`](../FQFP/CQM/Qudit/Channel/Compression.lean#L90)
- Library (physical) [`entropyExchange_eq`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Exchange.lean#L55)
- Library (concrete) [`entropyExchange_le_binEntropy_add`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Fano.lean#L104)
- Library (concrete) [`entropyExchange_le_binEntropy_add_of_rank`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Fano.lean#L113)

## Entropy exchange under composition · Nielsen and Chuang, Exercise 12.15

Each channel and the composite may have independently chosen dilations. The second channel receives the output of the first.

**proved** — Each of the three environment entropies is at most the sum of the other two, even when the channels change dimension.

- Proof (physical) [`exchangeTriangle`](../audit/QuantumInformation.lean#L301)
- Library (physical) [`entropyExchange_eq`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Exchange.lean#L55)
- Library (physical) [`entropyExchange_triangle`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeTriangle.lean#L58)

## Coherent information and capacity from a recovery test

F is the squared root fidelity of a purification after a round trip. Entropies use natural logs and capacity is in qubits per use.

**proved** — Subtract twice the input-rank Fano bound from the input entropy to lower-bound coherent information. Dividing by log 2 gives a lower bound on the original channel's operational quantum capacity.

- Proof (concrete) [`recoveryRate`](../audit/QuantumInformation.lean#L314)
- Library (physical) [`entanglementFidelity_eq_of_purification`](../FQFP/CQM/Qudit/Channel/Compression.lean#L96)
- Library (concrete) [`sub_coherentInfo_le_of_recovery`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L51)
- Library (concrete) [`le_quantumCapacity_of_recovery_fidelity`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L60)

## Entropy balance under perfect correction · Nielsen and Chuang, Exercise 12.16

Recovery restores the joint state with the input's purifying reference. No assumption is made on other inputs.

**proved** — The entropy increase from noise equals the recovery's entropy exchange on the noisy state. The original channel's coherent information equals the input entropy.

- Proof (physical) [`perfectRecoveryEntropy`](../audit/QuantumInformation.lean#L329)
- Library (physical) [`coherentInfo_eq_of_entanglementFidelity_eq_one`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L70)
- Library (physical) [`entropy_balance_of_entanglementFidelity_eq_one`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L79)
