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

## The CHSH square in textbook order

Nielsen and Chuang, Problem 2.3, equation (2.233). The settings Q, R and S, T are self-adjoint involutions on the two factors.

**proved** — The square of Q⊗S + R⊗S + R⊗T − Q⊗T is 4I + [Q,R]⊗[S,T].

- Proof (concrete) [`chshSquare`](../audit/CHSH.lean#L20)
- Library (concrete) [`chsh_sq`](../FQFP/CQM/Qudit/Measurement/CHSH.lean#L88)

## Tsirelson’s bound and necessary conditions for violation

Nielsen and Chuang, Problem 2.3, equation (2.234). The input can be mixed and each party measures two sign observables.

**proved** — The absolute CHSH expectation is at most 2√2. A value above 2 in absolute value requires entanglement and noncommuting settings on each side.

- Proof (concrete) [`chshBounds`](../audit/CHSH.lean#L33)
- Library (concrete) [`abs_expectation_chsh_le`](../FQFP/CQM/Qudit/Measurement/CHSH.lean#L107)
- Library (concrete) [`abs_expectation_chsh_le_of_commute`](../FQFP/CQM/Qudit/Measurement/CHSH.lean#L164)
- Library (concrete) [`isEntangled_of_lt_abs_expectation_chsh`](../FQFP/CQM/Qudit/Measurement/CHSH.lean#L158)

## Winning probabilities from joint binary measurements

The questions are independent uniform bits. Local sign measurements return a bit, with false representing +1. The outputs must differ only on the last question pair.

**proved** — Summing the eight winning events gives at most (2 + √2)/4 for any shared state and at most 3/4 for every separable state.

- Proof (concrete) [`chshGame`](../audit/CHSH.lean#L50)
- Library (concrete) [`chshWinProbability_le`](../FQFP/CQM/Qudit/Measurement/CHSHGame.lean#L89)
- Library (concrete) [`chshWinProbability_le_of_isSeparable`](../FQFP/CQM/Qudit/Measurement/CHSHGame.lean#L94)

## A Bell strategy attaining Tsirelson’s bound

Use the teleportation Bell pair with Z and X for Alice and (Z + X)/√2 and (Z − X)/√2 for Bob.

**proved** — The CHSH expectation equals 2√2 and the winning probability equals (2 + √2)/4, strictly greater than 3/4.

- Proof (physical) [`optimalBellStrategy`](../audit/CHSH.lean#L66)
- Library (physical) [`expectation_bellCHSH`](../FQFP/CQM/Qudit/Measurement/BellCHSH.lean#L100)
- Library (physical) [`bellCHSHWinProbability_bellDensity`](../FQFP/CQM/Qudit/Measurement/BellCHSH.lean#L147)

## CHSH violation under one-sided depolarization

Replace the Bell pair by the product of maximally mixed qubits with probability p. Keep the same four settings.

**proved** — The expectation equals (1 − p)2√2. The winning probability exceeds 3/4 exactly for p < 1 − √2/2. This certifies entanglement in that interval.

- Proof (concrete) [`noisyBellStrategy`](../audit/CHSH.lean#L75)
- Library (concrete) [`expectation_bellCHSH_depolarizing`](../FQFP/CQM/Qudit/Measurement/BellCHSH.lean#L112)
- Library (concrete) [`bellCHSHWinProbability_depolarizing_gt_iff`](../FQFP/CQM/Qudit/Measurement/BellCHSH.lean#L156)
- Library (concrete) [`isEntangled_bellDensity_depolarizing`](../FQFP/CQM/Qudit/Measurement/BellCHSH.lean#L170)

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
- Library (physical) [`teleportationLOCC_tensor_map`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L172)

## Teleportation with the classical record

Supply the Bell pair, remove Alice's empty register and encode the complete transcript in four orthogonal states.

**proved** — The local protocol and the teleportation program give the same joint channel to the message register and Bob's output.

- Proof (concrete) [`teleportationWithRecord`](../audit/Entanglement.lean#L113)
- Library (concrete) [`teleportationLOCC_record_eq_program`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L216)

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

## Orthogonal parts of a state difference · Nielsen and Chuang, Exercise 9.7

The two parts are positive operators and may have zero trace.

**proved** — The difference equals Q − R with QR = 0 and orthogonal ranges. Both traces equal half the trace norm of the difference.

- Proof (concrete) [`stateDifferenceParts`](../audit/EntropyContinuity.lean#L98)
- Library (concrete) [`exists_orthogonal_sub`](../FQFP/CQM/Qudit/Error/StateDifference.lean#L42)

## Strict concavity of entropy · Nielsen and Chuang, Exercise 11.18

The ensemble may have zero weights and a singular average state.

**proved** — The entropy of the average exceeds the average entropy exactly when two different states have positive weight.

- Proof (physical) [`strictEntropyConcavity`](../audit/EntropyEquality.lean#L21)
- Library (physical) [`holevoChi_pos_iff`](../FQFP/CQM/Qudit/Entropy/Holevo/Equality.lean#L60)
- Library (physical) [`vonNeumannEntropy_mix_eq_sum_iff`](../FQFP/CQM/Qudit/Entropy/Holevo/Equality.lean#L51)
- Library (physical) [`holevoChi_eq_zero_iff`](../FQFP/CQM/Qudit/Entropy/Holevo/Equality.lean#L40)

## Entropy of a mixture · Nielsen and Chuang, Theorem 11.10, Eq. (11.87)

The mixing gain is the entropy of the average state minus the average component entropy, in nats.

**proved** — The gain lies between zero and the Shannon entropy of the label. The upper bound is attained if a measurement recovers each positive-weight label with certainty.

- Proof (physical) [`entropyOfMixing`](../audit/EntropyContinuity.lean#L109)
- Library (physical) [`holevoChi_nonneg`](../FQFP/CQM/Qudit/Entropy/Holevo.lean#L70)
- Library (physical) [`vonNeumannEntropy_mix_le`](../FQFP/CQM/Qudit/Entropy/Holevo/Mixing.lean#L80)
- Library (physical) [`holevoChi_eq_shannonEntropy_of_perfect`](../FQFP/CQM/Qudit/Entropy/Holevo/Mixing.lean#L86)

## Equality in the entropy of mixing · Nielsen and Chuang, Theorem 11.10

The mixing gain is measured in nats. Fidelity is root fidelity. The square-root decoder includes an inconclusive outcome.

**proved** — The gain equals the label entropy exactly when distinct positive-weight signals have zero pairwise fidelity, equivalently when the square-root decoder identifies every such signal with certainty.

- Proof (physical) [`mixingUpperEndpoint`](../audit/EntropyEquality.lean#L93)
- Library (concrete) [`vonNeumannEntropy_mix_eq_iff_orthogonal`](../FQFP/CQM/Qudit/Entropy/Holevo/Orthogonal.lean#L130)
- Library (concrete) [`fidelity_eq_zero_iff`](../FQFP/CQM/Qudit/Error/Fidelity.lean#L401)
- Library (physical) [`holevoChi_eq_shannonEntropy_iff_prettyGood`](../FQFP/CQM/Qudit/Entropy/Holevo/Orthogonal.lean#L147)

## Conditional entropy with an arbitrary reference · Winter, Lemma 2

The full trace norm of the difference is at most 2ε. Entropies use natural logarithms and d is the dimension of A alone.

**proved** — The change in S(A|B) is bounded by 2ε log d + (1 + ε) h(ε/(1 + ε)). For mutual information add t log(d − 1) + h(t) with t = min(ε, 1 − 1/d).

- Proof (concrete) [`conditionalEntropyContinuity`](../audit/EntropyContinuity.lean#L120)
- Library (concrete) [`abs_sub_conditionalEntropy_le_of_traceDistance_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalContinuity.lean#L80)
- Library (concrete) [`abs_sub_mutualInfo_le_of_traceDistance_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalContinuity.lean#L88)

## Fannes and Fannes–Audenaert inequalities · Nielsen and Chuang, Theorem 11.6

T is the full trace norm of the difference. D = T/2 is trace distance, d is the dimension, and entropy uses natural logarithms.

**proved** — The absolute entropy change is at most D log(d−1) + h(D) for binary entropy h. It is also at most T log d − T log T when T ≤ 1/e and at most T log d + 1/e unconditionally.

- Proof (concrete) [`entropyContinuity`](../audit/EntropyContinuity.lean#L21)
- Library (concrete) [`abs_sub_vonNeumannEntropy_le_qaryEntropy`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Continuity.lean#L58)
- Library (concrete) [`abs_vonNeumannEntropy_sub_le_fannes`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Continuity.lean#L104)
- Library (concrete) [`abs_vonNeumannEntropy_sub_le_fannes_weak`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Continuity.lean#L122)

## Entropy error from an upper bound on trace distance

D ≤ ε is a trace distance guarantee. Write t = min(ε, 1−1/d) and h for binary entropy in nats.

**proved** — The entropy change is at most t log(d−1) + h(t), even for large tolerances. The Fannes estimate 2D log d − 2D log(2D) holds throughout D ≤ 1/e.

- Proof (concrete) [`entropyTolerance`](../audit/EntropyContinuity.lean#L37)
- Library (concrete) [`abs_sub_vonNeumannEntropy_le_of_traceDistance_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Continuity.lean#L85)
- Library (concrete) [`abs_vonNeumannEntropy_sub_le_fannes`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Continuity.lean#L104)

## Maximum entropy gap at fixed qubit distance

Fix the exact trace distance t anywhere in [0,1]. Entropy is measured in nats.

**proved** — The maximum absolute entropy difference is the binary entropy h(t). A pure basis state and a diagonal mixture attain it.

- Proof (physical) [`qubitEntropyGap`](../audit/EntropyContinuity.lean#L49)
- Library (concrete) [`abs_sub_vonNeumannEntropy_le_qaryEntropy`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Continuity.lean#L58)
- Library (physical) [`traceDistance_mixture_of_perfect`](../FQFP/CQM/Qudit/Measurement/DistinguishableMixture.lean#L48)
- Library (concrete) [`vonNeumannEntropy_mix_ofBasis_fin_two`](../FQFP/CQM/Qudit/Classical/Entropy.lean#L108)

## Mean output error and Holevo information

Both channels receive the same finite ensemble. Its mean output trace distance is at most ε. Write d for the output dimension and t = min(ε, 1−1/d).

**proved** — The Holevo information changes by at most min(log d, 2(t log(d−1) + h(t))) nats. No individual error guarantee is required.

- Proof (concrete) [`ensembleInformationStability`](../audit/EntropyContinuity.lean#L72)
- Library (concrete) [`abs_sub_holevoChi_map_le`](../FQFP/CQM/Qudit/Channel/Capacity/Continuity.lean#L37)

## Product-state capacity under channel perturbations

The input dimension is positive. For every pure input the output trace distance is at most ε. Write d for the output dimension and t = min(ε, 1−1/d).

**proved** — The suprema of achievable product-state rates differ by at most min(log d, 2(t log(d−1) + h(t))) nats per use.

- Proof (concrete) [`productCapacityStability`](../audit/EntropyContinuity.lean#L86)
- Library (concrete) [`abs_sub_productStateCapacity_le_of_forall_pure`](../FQFP/CQM/Qudit/Channel/Capacity/Continuity.lean#L114)

## Product-state capacity · Nielsen and Chuang, Theorem 12.8

Rates are in nats per use. The encoder prepares product states, and a joint measurement may report failure.

**proved** — The supremum of rates with vanishing maximum decoding error equals the supremum of single-use Holevo information over finite input ensembles.

- Proof (physical) [`productInputCapacity`](../audit/QuantumInformation.lean#L32)
- Library (physical) [`productStateCapacity_eq_holevoChi`](../FQFP/CQM/Qudit/Channel/Capacity/ProductStateCapacity.lean#L89)

## Reliable communication below the Holevo information

At length n the message count is ⌈exp(nR)⌉. Error is the maximum over messages.

**proved** — For a fixed finite input ensemble, every nonnegative rate R strictly below its output Holevo information is achievable.

- Proof (physical) [`reliableProductInputs`](../audit/QuantumInformation.lean#L44)
- Library (physical) [`achievesProductStateRate_of_lt_holevoChi`](../FQFP/CQM/Qudit/Channel/Capacity/ProductStateCapacity.lean#L79)

## Comparison of measurements on different systems

Total variation is half the sum of absolute differences. Trace distance uses half the trace norm.

**proved** — For finite outcomes, the distance of the two output distributions is bounded by the trace distance after mapping both states into one system, plus the two sums of effect errors divided by two.

- Proof (concrete) [`measurementTotalVariation`](../audit/Measurement.lean#L44)
- Library (concrete) [`sum_abs_probability_sub_div_two_le_of_pullback`](../FQFP/CQM/Qudit/Error/MeasurementComparison.lean#L109)

## A normalized limit of measurement distributions

For sufficiently large n, compare level n to each subsequent system through a common channel output. Per-outcome error budgets tend to zero.

**proved** — A single probability distribution is the pointwise limit. Eventually each outcome probability differs from its limit by at most the budget for that level.

- Proof (concrete) [`measurementLimit`](../audit/Measurement.lean#L54)
- Library (concrete) [`exists_probability_limit_of_pullback`](../FQFP/CQM/Qudit/Error/MeasurementComparison.lean#L159)

## Pulling a measurement back after qudit evolution

Both the qudit evolution and the embedding in the ambient Hilbert space are isometries.

**proved** — Measuring the evolved qudit with the pulled-back measurement reproduces each ambient outcome probability under the composite isometry.

- Proof (concrete) [`embeddedQuditReadout`](../audit/Measurement.lean#L34)
- Library (concrete) [`probability_comapQudit`](../FQFP/CQM/NormalState/Finite.lean#L108)
- Library (concrete) [`toNormalState_map`](../FQFP/CQM/NormalState/Finite.lean#L54)

## One qudit approximation for every finite measurement

Fix a normal state on a small complex Hilbert space and a positive tolerance. Use half the sum of absolute differences for total variation.

**proved** — There is a single embedded qudit state whose outcome distribution lies within the tolerance for every finite measurement on the ambient space.

- Proof (concrete) [`finiteStateMeasurementApproximation`](../audit/Measurement.lean#L69)
- Library (concrete) [`exists_qudit_approximation`](../FQFP/CQM/NormalState/Finite.lean#L136)
- Library (physical) [`sum_abs_probability_sub_div_two_le_traceDistance`](../FQFP/CQM/NormalState/Measurement.lean#L154)

## Zero spectral variance on mixed inputs

Outcomes are the distinct eigenvalues, with probabilities from the spectral measurement.

**proved** — The mean squared deviation is zero exactly when Aρ equals the mean times ρ. Degenerate eigenspaces are allowed.

- Proof (concrete) [`zeroOutcomeVariance`](../audit/Measurement.lean#L171)
- Library (concrete) [`variance_eq_sum`](../FQFP/CQM/Qudit/Measurement/Observable.lean#L195)
- Library (concrete) [`variance_eq_zero_iff`](../FQFP/CQM/Qudit/Measurement/Observable.lean#L214)

## Trace distance for a commuting cutoff

Project onto a closed subspace with positive retained probability. The projection commutes with the density operator.

**proved** — Half the trace norm of the difference from the normalized projected block equals the discarded probability.

- Proof (concrete) [`commutingCutoffDistance`](../audit/Measurement.lean#L80)
- Library (concrete) [`traceDistance_truncate_eq`](../FQFP/CQM/NormalState/Compression.lean#L146)

## Uniform approximation of discrete spectral dynamics

Fix a lower-bounded energy basis, a normal input state and a positive tolerance.

**proved** — One finite subspace, a state on it and a family of isometries approximate the output distributions within the tolerance for every real time and every finite measurement.

- Proof (concrete) [`uniformSpectralSimulation`](../audit/Measurement.lean#L91)
- Library (concrete) [`eventually_evolve_lt`](../FQFP/CQM/NormalState/Gibbs.lean#L162)
- Library (physical) [`sum_abs_probability_sub_div_two_le_traceDistance`](../FQFP/CQM/NormalState/Measurement.lean#L154)

## Trace distance to the thermal oscillator simulation

Use the number basis on ℓ² with positive gap Δ, inverse temperature β > 0 and the first N > 0 levels.

**proved** — At every real time the evolved finite state has trace distance exp(−β Δ N) from the stationary infinite thermal state.

- Proof (concrete) [`oscillatorThermalTail`](../audit/Measurement.lean#L107)
- Library (concrete) [`traceDistance_simulated`](../FQFP/CQM/NormalState/Oscillator.lean#L88)

## Extending a qudit measurement by an isometry

Embed the qudit in a complex Hilbert space and give the orthogonal complement its own outcome.

**proved** — Every embedded state preserves the probabilities of all original outcomes and gives the extra outcome probability zero.

- Proof (concrete) [`extendedQuditReadout`](../audit/Measurement.lean#L119)
- Library (concrete) [`probability_toNormalPOVM_extend_map`](../FQFP/CQM/NormalState/FiniteMeasurement.lean#L36)

## Postselection on a retained subspace

Extend a finite-outcome measurement on a closed subspace. The retained probability p is the trace of the projected state.

**proved** — The extra outcome has probability 1 − p. At p = 0 every other outcome has probability zero. For p > 0 their conditional law equals the measurement law on the normalized compression.

- Proof (concrete) [`cutoffReadout`](../audit/Measurement.lean#L130)
- Library (physical) [`probability_extend_subtype_none`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L137)
- Library (physical) [`sum_probability_extend_subtype_some`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L144)
- Library (physical) [`probability_extend_subtype_some_of_retained_eq_zero`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L151)
- Library (physical) [`probability_extend_subtype_some_div_retained`](../FQFP/CQM/NormalState/MeasurementExtension.lean#L171)

## Measuring the thermal tail of the harmonic oscillator

On ℓ² take positive gap Δ, inverse temperature β > 0 and the first N > 0 levels. Extend any finite measurement on those levels by one failure outcome.

**proved** — At every real time, both the thermal failure probability and the total variation distance from the finite simulation equal exp(−β Δ N).

- Proof (concrete) [`oscillatorMeasuredThermalTail`](../audit/Measurement.lean#L147)
- Library (concrete) [`probability_extend_none_thermal`](../FQFP/CQM/NormalState/OscillatorMeasurement.lean#L27)
- Library (concrete) [`totalVariation_extend_simulated`](../FQFP/CQM/NormalState/OscillatorMeasurement.lean#L40)

## Pauli readout of two-qubit channels

Nine local Pauli settings give four joint outcomes each. The probabilities are exact.

**proved** — Two channels with two-qubit outputs agree if every pure input gives identical output distributions for every setting.

- Proof (physical) [`twoQubitOutputTomography`](../audit/Measurement.lean#L25)
- Library (physical) [`channel_ext_readout`](../FQFP/QuantumProgram/Circuit/PauliString/Readout.lean#L135)

## Finite process tomography on qubit registers

Use exact joint probabilities for 3^n local Pauli settings. This counts experimental settings, not samples.

**proved** — A single family of 4^m pure preparations distinguishes every pair of channels from m to n qubits, including empty registers.

- Proof (physical) [`finiteProcessTomography`](../audit/Measurement.lean#L160)
- Library (physical) [`exists_process_tomography`](../FQFP/QuantumProgram/Circuit/PauliString/Readout.lean#L169)

## Four probes for qubit process tomography · Nielsen and Chuang, Exercise 8.33

Each input is a single qubit without a reference. Compare the full output states.

**proved** — Any three mixed or pure inputs miss a pair of distinct channels. Four fixed pure inputs distinguish all qubit channels.

- Proof (physical) [`qubitProcessMinimum`](../audit/ProcessTomography.lean#L16)
- Library (concrete) [`exists_ne_map_eq_of_card_lt`](../FQFP/CQM/Qudit/Channel/Process/Minimality.lean#L174)
- Library (concrete) [`exists_pure_determinesChannels`](../FQFP/CQM/Qudit/Channel/Process/Minimality.lean#L185)

## When input states fail to distinguish channels

Take the complex linear span of the input density operators.

**proved** — For output dimension at least two, a proper span is equivalent to indistinguishability of some distinct physical channels on the entire input family.

- Proof (concrete) [`incompleteProcessProbes`](../audit/ProcessTomography.lean#L32)
- Library (concrete) [`iff_span`](../FQFP/CQM/Qudit/Channel/Process/Minimality.lean#L126)

## Sharp input count with local Pauli readout

Use exact joint probabilities in every local setting. The count is for input preparations without a reference.

**proved** — Every k-input experiment misses some pair of m-to-n qubit channels exactly when n is positive and k is below 4^m.

- Proof (physical) [`insufficientProcessReadout`](../audit/ProcessTomography.lean#L48)
- Library (physical) [`exists_process_tomography_iff`](../FQFP/QuantumProgram/Circuit/PauliString/ProcessTomography.lean#L31)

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

## Independence of stabilizer generators · Nielsen and Chuang, Proposition 10.3

Signed Pauli generators are involutions. Products include the identity and exclude minus identity.

**proved** — Binary check rows are linearly independent exactly when no signed generator is a product of the others.

- Proof (concrete) [`stabilizerIndependence`](../audit/Stabilizer.lean#L20)
- Library (concrete) [`independent_signedCheck_iff`](../FQFP/QuantumProgram/Circuit/PauliString/StabilizerGenerators.lean#L159)

## Flipping one generator · Nielsen and Chuang, Proposition 10.4

Use Hermitian Pauli words with independent binary rows.

**proved** — A single Pauli conjugation negates any chosen generator and preserves every other generator.

- Proof (concrete) [`stabilizerSingleFlip`](../audit/Stabilizer.lean#L28)
- Library (concrete) [`exists_conjugate_checks`](../FQFP/QuantumProgram/Circuit/PauliString/StabilizerGenerators.lean#L71)

## Stabilizer dimensions · Nielsen and Chuang, Proposition 10.5

Use phase-free Pauli words with independent binary check rows. The all-positive sector is the code space.

**proved** — For m commuting checks on n qubits, every simultaneous signed eigenspace has dimension d satisfying d · 2^m = 2^n.

- Proof (concrete) [`stabilizerSectorDimension`](../audit/Pauli.lean#L107)
- Library (concrete) [`range_syndromeProjector`](../FQFP/QuantumProgram/Circuit/PauliString/Stabilizer.lean#L130)
- Library (concrete) [`finrank_range_syndromeProjector_mul`](../FQFP/QuantumProgram/Circuit/PauliString/Stabilizer.lean#L142)

## Quadratic Clifford synthesis · Nielsen and Chuang, Theorem 10.6

Conjugation by the unitary sends every Hermitian Pauli word to a signed Hermitian Pauli word.

**proved** — Up to a scalar of norm one, at most 144 n² H, S and CNOT instructions suffice on the original n qubits.

- Proof (concrete) [`cliffordQuadraticSynthesis`](../audit/Stabilizer.lean#L42)
- Library (concrete) [`synthesis`](../FQFP/QuantumProgram/Circuit/PauliString/CliffordSynthesis.lean#L149)

## Encoding stabilizer generators · Nielsen and Chuang, Problem 10.3

Select m distinct wires and m commuting signed checks with independent binary rows on n qubits.

**proved** — A circuit of at most 72 n m H, S and CNOT gates conjugates the designated Z generators to all target checks, including their signs. No standard form is required.

- Proof (concrete) [`stabilizerEncoder`](../audit/Stabilizer.lean#L57)
- Library (concrete) [`exists_stabilizer_encoder`](../FQFP/QuantumProgram/Circuit/PauliString/CliffordSynthesis.lean#L177)

## Binary Knill–Laflamme criterion for stabilizer codes

The encoding has the signed sector as its image. Commuting checks may be redundant but cannot generate minus identity.

**proved** — All pairwise error compressions are scalar exactly when equal syndromes imply that the binary difference belongs to the check span.

- Proof (concrete) [`stabilizerScalarCriterion`](../audit/Stabilizer.lean#L77)
- Library (concrete) [`knillLaflamme_iff_syndrome`](../FQFP/QuantumProgram/Circuit/PauliString/StabilizerCorrection.lean#L242)

## Stabilizer recovery · Nielsen and Chuang, Theorem 10.8

Signed commuting checks exclude minus identity. Pauli errors with equal syndrome differ by a stabilizer up to phase.

**proved** — There is a nonzero isometric encoding onto the joint eigenspace and one recovery for every channel with Kraus operators in the error span.

- Proof (concrete) [`stabilizerRecovery`](../audit/Stabilizer.lean#L89)
- Library (concrete) [`syndromeEncoding_comp_adjoint`](../FQFP/QuantumProgram/Circuit/PauliString/StabilizerCorrection.lean#L160)
- Library (concrete) [`exists_recovery_of_syndrome`](../FQFP/QuantumProgram/Circuit/PauliString/StabilizerCorrection.lean#L272)
- Library (concrete) [`syndromeProjector_ne_zero_iff`](../FQFP/QuantumProgram/Circuit/PauliString/StabilizerCorrection.lean#L133)
- Library (concrete) [`range_syndromeProjector`](../FQFP/QuantumProgram/Circuit/PauliString/Stabilizer.lean#L130)

## Random unitary representation of unital qubit channels · Nielsen and Chuang, Problem 8.3

The system has complex dimension two. The channel fixes the identity operator.

**proved** — A single finite distribution over unitaries realizes the channel by averaging conjugations on every input operator.

- Proof (concrete) [`unitalQubitDecomposition`](../audit/QuantumBirkhoff.lean#L16)
- Library (concrete) [`isRandomUnitary_iff_isUnital_of_finrank_eq_two`](../FQFP/CQM/Qudit/Channel/UnitalQubit.lean#L206)
- Library (concrete) [`toSuperoperator_randomUnitaryOfDistribution`](../FQFP/CQM/Qudit/Channel/RandomUnitary.lean#L71)

## Odd-dimensional Werner–Holevo channels

The dimension n is odd and at least three. The transpose uses the specified orthonormal basis.

**proved** — The map X ↦ (tr(X) I − Xᵀ)/(n − 1) is a unital quantum channel with no random unitary representation.

- Proof (concrete) [`oddWernerHolevo`](../audit/QuantumBirkhoff.lean#L28)
- Library (concrete) [`toMatrix_wernerHolevo`](../FQFP/CQM/Qudit/Channel/WernerHolevo.lean#L145)
- Library (concrete) [`isUnital_wernerHolevo`](../FQFP/CQM/Qudit/Channel/WernerHolevo.lean#L152)
- Library (concrete) [`not_isRandomUnitary_wernerHolevo`](../FQFP/CQM/Qudit/Channel/WernerHolevo.lean#L191)

## Dimension threshold for the quantum Birkhoff property · Nielsen and Chuang, Problem 8.3

Fix any finite system, including dimensions zero and one. The unitary mixture must implement the entire channel.

**proved** — A unital channel that is not random unitary exists exactly when the system has dimension at least three.

- Proof (concrete) [`unitalCounterexampleIff`](../audit/QuantumBirkhoff.lean#L39)
- Library (concrete) [`forall_isUnital_isRandomUnitary_iff`](../FQFP/CQM/Qudit/Channel/QuantumBirkhoff.lean#L41)
- Library (concrete) [`exists_isUnital_not_isRandomUnitary`](../FQFP/CQM/Qudit/Channel/WernerHolevo.lean#L286)

## Spectral mixing under unital channels

The channel acts on one finite system and preserves the identity operator. Use natural logarithms.

**proved** — For each input, the sum of the k largest eigenvalues cannot increase for any k, and von Neumann entropy cannot decrease.

- Proof (concrete) [`unitalMixing`](../audit/Pauli.lean#L96)
- Library (physical) [`majorize_map`](../FQFP/CQM/Qudit/Channel/MixedUnitary.lean#L143)
- Library (physical) [`vonNeumannEntropy_le_map`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Unital.lean#L27)

## Equality under a unital channel

The unitary may depend on the input state.

**proved** — A unital channel preserves the entropy of an input exactly when its output is a unitary image of that input.

- Proof (physical) [`unitalEntropyEquality`](../audit/EntropyEquality.lean#L28)
- Library (physical) [`vonNeumannEntropy_eq_iff`](../FQFP/CQM/Qudit/Entropy/VonNeumann/UnitalEquality.lean#L74)
- Library (physical) [`vonNeumannEntropy_eq_iff`](../FQFP/CQM/Qudit/Entropy/VonNeumann/UnitalEquality.lean#L59)

## Strict entropy gain under measurement · Nielsen and Chuang, Theorem 11.9 and Exercise 11.20

The outcome of a finite projective measurement is discarded. Projection ranks are unrestricted.

**proved** — The output entropy strictly exceeds the input entropy exactly when the unread measurement changes the state.

- Proof (physical) [`projectiveEntropyGain`](../audit/EntropyEquality.lean#L35)
- Library (physical) [`vonNeumannEntropy_le_luders_toChannel_map`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Unital.lean#L45)
- Library (physical) [`vonNeumannEntropy_luders_eq_iff`](../FQFP/CQM/Qudit/Entropy/VonNeumann/UnitalEquality.lean#L81)

## Unread projective measurements · Nielsen and Chuang, Exercise 11.20

Forget the outcome of a finite Lüders measurement by orthogonal projections. Use natural logarithms.

**proved** — One finite unitary ensemble realizes the channel on every operator. Each output spectrum is majorized by the input spectrum, and von Neumann entropy cannot decrease.

- Proof (concrete) [`projectiveMixing`](../audit/Pauli.lean#L78)
- Library (physical) [`isRandomUnitary_luders_toChannel`](../FQFP/CQM/Qudit/Measurement/RandomUnitary.lean#L127)
- Library (physical) [`majorize_map`](../FQFP/CQM/Qudit/Channel/MixedUnitary.lean#L175)
- Library (physical) [`vonNeumannEntropy_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Unital.lean#L38)

## Kraus variance and perfect entanglement fidelity

The input is a density operator and the Kraus family represents a trace-preserving channel. The trace products put the input first.

**proved** — One minus entanglement fidelity is the sum of Tr(ρ Eᵢ† Eᵢ) − |Tr(ρ Eᵢ)|². It vanishes exactly when each Eᵢρ is a scalar multiple of ρ.

- Proof (concrete) [`krausVariance`](../audit/ErrorCorrection.lean#L136)
- Library (concrete) [`one_sub_entanglementFidelity_eq_sum_opVariance`](../FQFP/CQM/Qudit/Error/KrausVariance.lean#L39)
- Library (concrete) [`entanglementFidelity_eq_one_iff_kraus`](../FQFP/CQM/Qudit/Error/KrausVariance.lean#L49)

## Perfect recovery on the support

Support inclusion is expressed by absolute continuity. The channel acts on the signal only.

**proved** — Entanglement fidelity is one exactly when every supported pure state is fixed. The same guarantee then holds for all inputs with smaller support.

- Proof (physical) [`perfectOnSupport`](../audit/ErrorCorrection.lean#L155)
- Library (physical) [`entanglementFidelity_eq_one_iff_forall_pure`](../FQFP/CQM/Qudit/Error/KrausVariance.lean#L86)
- Library (physical) [`entanglementFidelity_eq_one_of_absolutelyContinuous`](../FQFP/CQM/Qudit/Error/KrausVariance.lean#L75)

## One purified input certifies a recovery channel

The encoding is isometric and the pure test has a full-support logical marginal. The reference is untouched.

**proved** — Recovery after noise agrees with the encoder as a channel if and only if it restores the chosen encoded pure test state.

- Proof (concrete) [`singleRecoveryTest`](../audit/ErrorCorrection.lean#L164)
- Library (concrete) [`corrects_iff_entanglementFidelity_eq_one`](../FQFP/CQM/Qudit/ErrorCorrection/Fidelity.lean#L61)
- Library (physical) [`entanglementFidelity_map`](../FQFP/CQM/Qudit/ErrorCorrection/Fidelity.lean#L32)

## From one maximally entangled test to worst-case recovery loss

Loss is one minus squared fidelity. The test purifies the maximally mixed logical state before encoding.

**proved** — For every joint logical input and every reference the encoded loss after noise and recovery is at most the test loss times the logical dimension.

- Proof (concrete) [`approximateRecoveryTest`](../audit/ErrorCorrection.lean#L179)
- Library (concrete) [`one_sub_fidelity_sq_recovery_le_finrank_mul`](../FQFP/CQM/Qudit/ErrorCorrection/Fidelity.lean#L93)
- Library (physical) [`entanglementFidelity_map`](../FQFP/CQM/Qudit/ErrorCorrection/Fidelity.lean#L32)

## Code projector criterion for perfect performance on one input

The noise Kraus family is trace preserving and the logical input has full support.

**proved** — The Knill–Laflamme projector equations with a positive semidefinite coefficient matrix hold exactly when some recovery achieves unit entanglement fidelity on that encoded input.

- Proof (concrete) [`projectorRecoveryTest`](../audit/ErrorCorrection.lean#L193)
- Library (concrete) [`knillLaflamme_iff_projector`](../FQFP/CQM/Qudit/ErrorCorrection/Projector.lean#L58)
- Library (concrete) [`knillLaflamme_iff_exists_perfect_entanglementFidelity`](../FQFP/CQM/Qudit/ErrorCorrection/Fidelity.lean#L105)

## Knill–Laflamme error correction

The code projector P is the range projection of an isometric encoder. The noise has a finite trace-preserving Kraus family E.

**proved** — There is a positive semidefinite matrix α with P Eᵢ† Eⱼ P = αᵢⱼ P exactly when a recovery channel restores the encoding as a channel on the logical system.

- Proof (concrete) [`errorCorrectionCriterion`](../audit/ErrorCorrection.lean#L22)
- Library (concrete) [`knillLaflamme_iff_projector`](../FQFP/CQM/Qudit/ErrorCorrection/Projector.lean#L58)
- Library (concrete) [`knillLaflamme_iff_exists_correcting_channel`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L128)

## Error correction on a logical subsystem

Encode the logical and gauge systems together. The logical space is nonzero and the noise has a finite trace-preserving Kraus family.

**proved** — A decoder recovers exactly the logical marginal for every joint input if and only if all compressed error products have the form I ⊗ Bᵢⱼ with Bᵢⱼ acting only on the gauge.

- Proof (concrete) [`subsystemCriterion`](../audit/ErrorCorrection.lean#L33)
- Library (concrete) [`subsystemKnillLaflamme_iff_exists_decoder`](../FQFP/CQM/Qudit/ErrorCorrection/Subsystem.lean#L225)

## Recovering a logical subsystem with a reference

Tensor the entire encoding, noise and decoding process with the identity on an arbitrary finite reference.

**proved** — A correct decoder returns precisely the input with the gauge traced out, including the correlations between the logical subsystem and the reference.

- Proof (physical) [`subsystemWithReference`](../audit/ErrorCorrection.lean#L44)
- Library (physical) [`map_tensor_id`](../FQFP/CQM/Qudit/ErrorCorrection/Subsystem.lean#L42)

## Parallel correction of independent noise

Each code admits its own recovery for its noise channel. The joint noise channel is the tensor product of the two channels.

**proved** — Tensoring the two recoveries restores the joint encoding as a channel, even on entangled logical inputs.

- Proof (physical) [`parallelRecovery`](../audit/ErrorCorrection.lean#L55)
- Library (physical) [`tensor`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L64)

## A single recovery for the error span

The original error family satisfies the Knill–Laflamme equations. No normalization or linear independence of that family is assumed.

**proved** — One channel corrects every trace-preserving noise process with a finite Kraus family drawn from the complex span of these errors.

- Proof (concrete) [`commonRecovery`](../audit/ErrorCorrection.lean#L64)
- Library (concrete) [`exists_correcting_channel_of_mem_span`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L145)

## Linear recombination without trace preservation

Each product of a recovery branch and an error is scalar on the code. Allow any finite set of complex linear combinations of the errors.

**proved** — On all logical input operators, noise followed by the same recovery gives a single nonnegative multiple of the encoding. The factor may be zero.

- Proof (concrete) [`unnormalizedCorrection`](../audit/ErrorCorrection.lean#L73)
- Library (concrete) [`linearCombination`](../FQFP/CQM/Qudit/ErrorCorrection/Basic.lean#L73)
- Library (concrete) [`exists_nonneg_smul`](../FQFP/CQM/Qudit/ErrorCorrection/Channel.lean#L102)

## Independence of the syndrome from the logical state

Measure a projective syndrome and apply its unitary correction. Assume that discarding the syndrome recovers the encoding exactly.

**proved** — The joint output is the product of the encoded state and a classical record whose distribution is independent of the logical input.

- Proof (physical) [`syndromeIndependence`](../audit/ErrorCorrection.lean#L85)
- Library (physical) [`recorded_eq_tensor`](../FQFP/QuantumProgram/Circuit/Syndrome.lean#L61)

## Three-qubit repetition code

The encoder maps each logical basis state to the threefold repetition of its bit.

**proved** — The identity and the three single-site X operators satisfy the Knill–Laflamme conditions together.

- Proof (concrete) [`repetitionCode`](../audit/ErrorCorrection.lean#L96)
- Library (concrete) [`encode_basis`](../FQFP/QuantumProgram/Examples/BitFlipCode.lean#L40)
- Library (concrete) [`error_zero`](../FQFP/QuantumProgram/Examples/BitFlipCode.lean#L52)
- Library (concrete) [`error_succ`](../FQFP/QuantumProgram/Examples/BitFlipCode.lean#L55)
- Library (concrete) [`knillLaflamme`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L55)

## Stabilizers of the repetition code

The checks are Pauli Z products on the adjacent pairs of sites.

**proved** — The two checks commute and their simultaneous +1 eigenspace equals the image of the encoder.

- Proof (concrete) [`bitFlipStabilizers`](../audit/ErrorCorrection.lean#L105)
- Library (concrete) [`commute_stabilizer`](../FQFP/QuantumProgram/Examples/BitFlipStabilizer.lean#L49)
- Library (concrete) [`mem_range_encode_iff`](../FQFP/QuantumProgram/Examples/BitFlipStabilizer.lean#L191)

## Sequential parity measurements

Read the parity of the first pair and then of the second pair. Relabel the two binary outcomes as one of four syndromes.

**proved** — The resulting instrument agrees with the recovery program's measurement, including the state change in every branch.

- Proof (physical) [`bitFlipMeasurement`](../audit/ErrorCorrection.lean#L112)
- Library (physical) [`measure_eq_bind_parities`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L38)

## Identifying each single bit flip

The error label is zero for no flip and one through three for a flip on a specified site.

**proved** — The feedback program restores each encoded qubit state and records the error label with certainty.

- Proof (physical) [`bitFlipRecord`](../audit/ErrorCorrection.lean#L118)
- Library (physical) [`recorded_flip`](../FQFP/QuantumProgram/Examples/BitFlipRecovery.lean#L60)

## Correcting coherent combinations with a reference

Each noise branch is in the complex span of the identity and the three single bit flips. The sum of the branches preserves trace.

**proved** — After correction and discarding the syndrome, the joint state of the encoded qubit and any finite reference is restored exactly.

- Proof (concrete) [`bitFlipWithReference`](../audit/ErrorCorrection.lean#L125)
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

- Proof (concrete) [`borrowedGateAction`](../audit/QuantumInformation.lean#L58)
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

- Proof (concrete) [`borrowedGateWithReference`](../audit/QuantumInformation.lean#L74)
- Library (concrete) [`withReference`](../FQFP/QuantumProgram/Logic/Register/BorrowedAncilla.lean#L52)

## Stationary states · Nielsen and Chuang, Exercises 9.9 and 9.10

The finite-dimensional state space is nonzero. Strict contraction compares distinct density states in trace distance without a prescribed rate.

**proved** — Every channel from the system to itself has a stationary state. A strictly contractive channel has exactly one.

- Proof (physical) [`channelFixedPoints`](../audit/QuantumInformation.lean#L347)
- Library (physical) [`exists_fixedPoint`](../FQFP/CQM/Qudit/Channel/FixedPoint.lean#L75)
- Library (physical) [`existsUnique_fixedPoint`](../FQFP/CQM/Qudit/Channel/FixedPoint.lean#L94)

## Common stationary state of commuting channels

The system has nonzero dimension. Channel actions commute pairwise on density states.

**proved** — One density state is fixed by every channel in the family, even when the index set is infinite.

- Proof (physical) [`commonStationaryState`](../audit/QuantumInformation.lean#L355)
- Library (physical) [`exists_common_fixedPoint`](../FQFP/CQM/Qudit/Channel/FixedPoint.lean#L50)

## Mixing with a fixed state · Nielsen and Chuang, Exercise 9.11

Each step prepares τ with probability p in [0, 1] and otherwise applies Φ. The prepared state need not be stationary.

**proved** — A channel realizes the mixture on every input. After n steps, the trace distance equals (1 − p)ⁿ times the distance after n applications of Φ alone. For p > 0 the channel strictly contracts distinct inputs and all iterates converge to its unique stationary state.

- Proof (physical) [`replacementDynamics`](../audit/QuantumInformation.lean#L362)
- Library (physical) [`mix_map`](../FQFP/CQM/Qudit/Channel/Mixing.lean#L60)
- Library (physical) [`traceDistance_iterate_mix_replacement`](../FQFP/CQM/Qudit/Channel/Mixing.lean#L67)
- Library (physical) [`strictlyContractive_mix_replacement`](../FQFP/CQM/Qudit/Channel/Mixing.lean#L98)
- Library (physical) [`existsUnique_fixedPoint_mix_replacement`](../FQFP/CQM/Qudit/Channel/Mixing.lean#L106)
- Library (physical) [`tendsto_iterate_mix_replacement`](../FQFP/CQM/Qudit/Channel/Mixing.lean#L113)

## Stationary states of the bit-flip channel · Nielsen and Chuang, Exercise 9.13

The qubit undergoes Pauli X with probability p and stays unchanged with probability 1 − p.

**proved** — Trace distance never increases, and no choice of p gives strict contraction. At p = 0 every state is stationary. For 0 < p ≤ 1 exactly the states diagonal in the X eigenbasis are stationary.

- Proof (concrete) [`bitFlipStationary`](../audit/QuantumInformation.lean#L382)
- Library (physical) [`traceDistance_map_le`](../FQFP/CQM/Qudit/Error/Channel.lean#L124)
- Library (physical) [`not_strictlyContractive_bitFlip`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L196)
- Library (concrete) [`map_bitFlip_eq_self_iff`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L188)

## Bit flips by unread measurement · Nielsen and Chuang, Exercise 10.2

The flip probability satisfies 0 ≤ p ≤ 1/2, so 2p is a valid measurement probability.

**proved** — The channel equals a mixture of the identity and the unread Lüders measurement of X, with measurement weight 2p. The two basis vectors have X eigenvalues +1 and −1 respectively.

- Proof (concrete) [`bitFlipByUnreadMeasurement`](../audit/QuantumInformation.lean#L395)
- Library (concrete) [`pauliX_xBasis`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L150)
- Library (concrete) [`bitFlip_eq_mix_dephase`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L183)
- Library (concrete) [`dephase_eq_luders`](../FQFP/CQM/Qudit/Channel/Process/Classical.lean#L102)

## Repeated bit flips

Each step flips with probability p in [0, 1]. The comparison state is the result of measuring X on the initial input and discarding the outcome.

**proved** — After n steps the trace distance to the comparison state is |1 − 2p|ⁿ times the initial distance. The iterates converge to that state for 0 < p < 1. At p = 1 two steps restore the input.

- Proof (concrete) [`bitFlipDynamics`](../audit/QuantumInformation.lean#L406)
- Library (concrete) [`bitFlip_eq_phaseFlip`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L169)
- Library (concrete) [`traceDistance_iterate_phaseFlip_dephase`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L124)
- Library (concrete) [`tendsto_iterate_phaseFlip`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L133)
- Library (concrete) [`involutive_phaseFlip_one`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L115)

## Unambiguous pure-state discrimination · Nielsen and Chuang, Exercise 2.64

Each input must sometimes be identified correctly. Wrong labels have probability zero and an inconclusive outcome is allowed.

**proved** — A finite family admits such a measurement exactly when its state vectors are linearly independent. This includes the empty family.

- Proof (concrete) [`pureDiscrimination`](../audit/QuantumInformation.lean#L621)
- Library (concrete) [`exists_isUnambiguous_pure_iff`](../FQFP/CQM/Qudit/Measurement/Discrimination.lean#L126)

## Unambiguous identification of mixed states

The support is the range of the density operator. The competing subspace is the span of the other supports.

**proved** — Identification with positive success on each label and no wrong outcomes is possible exactly when each support has a vector outside the competing subspace. The number of labels cannot exceed the dimension.

- Proof (concrete) [`mixedDiscrimination`](../audit/QuantumInformation.lean#L630)
- Library (concrete) [`exists_isUnambiguous_iff`](../FQFP/CQM/Qudit/Measurement/Discrimination.lean#L115)
- Library (concrete) [`card_le_finrank`](../FQFP/CQM/Qudit/Measurement/Discrimination.lean#L138)

## Success and failure bounds for unambiguous measurements

F is root fidelity. Failure means the inconclusive outcome. Equal priors apply to the selected pair of labels.

**proved** — For n labels the uniform detector retains at least 1/n of any feasible detector's success on each label. For any distinct pair the product of failure probabilities is at least F² and average success is at most 1 − F.

- Proof (physical) [`discriminationBounds`](../audit/QuantumInformation.lean#L643)
- Library (physical) [`success_le_card_mul_discrimination`](../FQFP/CQM/Qudit/Measurement/DiscriminationBound.lean#L57)
- Library (physical) [`fidelity_sq_le_mul_inconclusive`](../FQFP/CQM/Qudit/Measurement/DiscriminationBound.lean#L89)
- Library (physical) [`average_success_le_one_sub_fidelity`](../FQFP/CQM/Qudit/Measurement/DiscriminationBound.lean#L96)

## Exact square-root measurement on the support of a mixture

The finite ensemble may have zero priors. W is the inverse square root of the average state, extended by zero on its kernel.

**proved** — The label effects are the prior-weighted densities conjugated by W. The average square root reverses this construction. An input yields a label with certainty exactly when its support lies in the support of the average state.

- Proof (concrete) [`squareRootEffects`](../audit/QuantumInformation.lean#L667)
- Library (concrete) [`invSqrt_mul_op_mul_invSqrt`](../FQFP/CQM/Qudit/State/Spectral/InverseSqrt.lean#L87)
- Library (concrete) [`prettyGood_op_some`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoder.lean#L66)
- Library (concrete) [`sqrt_mul_prettyGood_mul_sqrt`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoder.lean#L105)
- Library (concrete) [`probability_prettyGood_none_eq_zero_iff`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoder.lean#L75)

## Joint probabilities for pretty-good decoding

The joint probability of input i and output j is the prior of i times the conditional probability of j given i.

**proved** — The output on the mixture reproduces the prior. The joint matrix is symmetric and each squared entry is bounded by the product of the corresponding diagonal entries. Conditional success is at least the prior. On positive-prior inputs all errors are wrong labels.

- Proof (physical) [`squareRootOutcomes`](../audit/QuantumInformation.lean#L681)
- Library (physical) [`probability_prettyGood_mix`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean#L82)
- Library (physical) [`prettyGood_detailedBalance`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoder.lean#L94)
- Library (physical) [`prettyGood_confusion_sq_le`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean#L91)
- Library (physical) [`weight_le_prettyGood_probability`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean#L118)
- Library (physical) [`prettyGood_error_eq_sum`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoder.lean#L82)

## Average performance of pretty-good decoding

Each input has one distinct correct outcome. All other outcomes count as errors. Success is averaged with the ensemble priors.

**proved** — Pretty-good success is at least the square of the success of any competing finite measurement. For any decoder with an optional inconclusive outcome, pretty-good error is at most twice its error.

- Proof (physical) [`squareRootSuccess`](../audit/QuantumInformation.lean#L696)
- Library (physical) [`success_sq_le_prettyGood`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean#L135)
- Library (physical) [`prettyGood_error_le_twice`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean#L152)

## Discrimination of repeated pure signals

Draw one label and prepare n copies. Sum over ordered pairs of different labels, weighting each by the geometric mean of its priors.

**proved** — The average error of the square-root measurement is bounded by the weighted sum of absolute inner products raised to 2n. This includes the empty block and zero priors.

- Proof (concrete) [`pureCopyError`](../audit/CopyDiscrimination.lean#L18)
- Library (physical) [`prettyGood_error_le_sum_affinity`](../FQFP/CQM/Qudit/Measurement/DecoderAffinity.lean#L152)
- Library (concrete) [`affinity_pure_pure`](../FQFP/CQM/Qudit/Error/Affinity.lean#L76)
- Library (physical) [`affinity_tensorCopies`](../FQFP/CQM/Qudit/Error/Affinity.lean#L94)
- Library (physical) [`prettyGood_error_tensorCopies_le`](../FQFP/CQM/Qudit/Measurement/CopyDiscrimination.lean#L68)

## Asymptotically reliable discrimination of mixed states

The finite set of labels and priors are fixed. The receiver can use a different joint measurement at each block size. Inconclusive outcomes count as errors.

**proved** — Some sequence of measurements achieves success tending to one exactly when distinct positive-weight labels encode distinct states. The square-root decoder suffices.

- Proof (physical) [`reliableCopyReadout`](../audit/CopyDiscrimination.lean#L32)
- Library (physical) [`tendsto_successProbability_prettyGood_tensorCopies_iff`](../FQFP/CQM/Qudit/Measurement/CopyDiscrimination.lean#L77)
- Library (physical) [`min_weight_le_error_of_state_eq`](../FQFP/CQM/Qudit/Measurement/CopyDiscrimination.lean#L43)
- Library (physical) [`success_sq_le_prettyGood`](../FQFP/CQM/Qudit/Measurement/EnsembleDecoderBound.lean#L135)

## Copying mixtures · Nielsen and Chuang, Problem 12.4

Use a common blank and any map preserving binary mixtures. D denotes trace distance with the factor 1/2.

**proved** — If the map copies two distinct densities exactly, it fails on every proper mixture of them. The exact error is 2p(1 − p) D(ρ,σ)².

- Proof (physical) [`affineCloning`](../audit/QuantumInformation.lean#L511)
- Library (physical) [`mix_tensor`](../FQFP/CQM/Qudit/Channel/CloningError.lean#L45)
- Library (physical) [`traceDistance_cloning_mix_of_map_mix`](../FQFP/CQM/Qudit/Channel/CloningError.lean#L74)

## Broadcasting a binary mixture

The input states have zero root fidelity. One channel works for all weights p in [0,1].

**proved** — Each output marginal equals the input mixture. The trace distance from two independent copies is 2p(1 − p), reaching 1/2 at the midpoint.

- Proof (physical) [`broadcastMixtures`](../audit/QuantumInformation.lean#L531)
- Library (physical) [`exists_broadcasting_mixtures`](../FQFP/CQM/Qudit/Channel/CloningError.lean#L151)

## A lower bound on worst-case cloning error

The input dimension is at least two. Error is the joint trace distance to two independent copies of the input.

**proved** — For any channel some input has error at least 1/4. The error on a mixture plus the weighted endpoint errors is at least 2p(1 − p) times the squared input trace distance.

- Proof (concrete) [`approximateCloning`](../audit/QuantumInformation.lean#L539)
- Library (concrete) [`exists_quarter_le_cloningError`](../FQFP/CQM/Qudit/Channel/CloningError.lean#L133)
- Library (physical) [`le_cloningError_mix_add`](../FQFP/CQM/Qudit/Channel/CloningError.lean#L115)

## Information gain and disturbance · Nielsen and Chuang, Proposition 12.18

The first output is the signal and the second is the probe. Angles use root fidelity.

**proved** — The increase in separation of product targets is bounded by the sum of output angle errors. For inputs with positive fidelity, unchanged signals in product outputs force identical probes. For pure inputs, preserving both signal marginals suffices.

- Proof (physical) [`probeDisturbance`](../audit/QuantumInformation.lean#L550)
- Library (physical) [`probe_angle_gap_le`](../FQFP/CQM/Qudit/Channel/InformationDisturbance.lean#L66)
- Library (physical) [`probe_eq_of_map_tensor`](../FQFP/CQM/Qudit/Channel/InformationDisturbance.lean#L56)
- Library (physical) [`partialTraceLeft_eq_of_undisturbed`](../FQFP/CQM/Qudit/Channel/InformationDisturbance.lean#L76)

## Information in a measurement record

The input states are pure with positive root fidelity. Disturbance is measured after discarding the outcome of a finite instrument.

**proved** — If both signals are preserved, all outcome probabilities agree. Any outcome with unequal probabilities certifies disturbance of at least one signal.

- Proof (physical) [`instrumentDisturbance`](../audit/QuantumInformation.lean#L562)
- Library (physical) [`probability_eq_of_undisturbed`](../FQFP/CQM/Qudit/Channel/InformationDisturbance.lean#L92)
- Library (physical) [`disturbed_of_probability_ne`](../FQFP/CQM/Qudit/Channel/InformationDisturbance.lean#L104)

## A mixed input can leave a distinct probe record

The signal and probe are qubits. The pair consists of a pure state and a mixed state with squared fidelity 1/2.

**proved** — A channel preserves both signal marginals and leaves different probe states. For the mixed signal the joint output is at trace distance 1/2 from two independent copies.

- Proof (physical) [`mixedProbeExample`](../audit/QuantumInformation.lean#L572)
- Library (physical) [`exists_broadcasting_mixtures`](../FQFP/CQM/Qudit/Channel/CloningError.lean#L151)
- Library (physical) [`partialTraceLeft_eq_of_undisturbed`](../FQFP/CQM/Qudit/Channel/InformationDisturbance.lean#L76)

## Trace distance as a measurement maximum · Nielsen and Chuang, Theorem 9.1

Total variation is half the sum of absolute differences of outcome probabilities.

**proved** — The greatest total variation over measurements with any finite outcome type equals the trace distance of the two states.

- Proof (physical) [`measuredTraceDistance`](../audit/Helstrom.lean#L17)
- Library (physical) [`isGreatest_measuredTraceDistance`](../FQFP/CQM/Qudit/Measurement/Helstrom.lean#L60)
- Library (physical) [`sum_abs_probability_sub_div_two_le_traceDistance`](../FQFP/CQM/Qudit/Error/MeasurementComparison.lean#L101)

## Binary discrimination with equal priors

Outcome zero accepts the first state. D is the trace distance.

**proved** — The maximum success probability is (1 + D)/2. The minimum sum of the type I error budget and the optimal type II error is 1 − D.

- Proof (physical) [`equalPriorDiscrimination`](../audit/Helstrom.lean#L26)
- Library (concrete) [`exists_projective_probability_sub_eq_traceDistance`](../FQFP/CQM/Qudit/Measurement/Helstrom.lean#L137)
- Library (physical) [`abs_probability_sub_le_traceDistance`](../FQFP/CQM/Qudit/Error/TraceDistance.lean#L159)
- Library (physical) [`isLeast_add_optimalTypeIIError`](../FQFP/CQM/Qudit/Measurement/HypothesisTesting/Helstrom.lean#L62)

## Helstrom bound and optimal binary testing for arbitrary priors

For prior p in [0,1], D is the full trace norm of pρ − (1 − p)σ. Outcome zero guesses ρ.

**proved** — Every binary measurement succeeds with probability at most (1 + D)/2 and two projections attain it. The minimum weighted error on the optimal testing curve is (1 − D)/2.

- Proof (concrete) [`helstromDiscrimination`](../audit/Helstrom.lean#L43)
- Library (concrete) [`exists_projective_weightedSuccess_eq`](../FQFP/CQM/Qudit/Measurement/Helstrom.lean#L127)
- Library (concrete) [`weightedSuccess_le`](../FQFP/CQM/Qudit/Measurement/Helstrom.lean#L100)
- Library (concrete) [`isLeast_weighted_optimalTypeIIError`](../FQFP/CQM/Qudit/Measurement/HypothesisTesting/Helstrom.lean#L26)

## Comparing mixtures with different priors · Nielsen and Chuang, Theorems 9.3 and 9.7

Trace distance is half the trace norm. Fidelity is unsquared. The ensembles share a finite label set and may assign zero mass to different labels.

**proved** — The trace distance is at most total variation plus the sum of component distances weighted by the smaller prior at each label. The sum of component fidelities weighted by geometric means bounds the mixture fidelity from below.

- Proof (physical) [`ensembleMixtureBounds`](../audit/QuantumInformation.lean#L829)
- Library (physical) [`traceDistance_mixture_le_sum_min_mul`](../FQFP/CQM/Qudit/Error/TraceDistanceMixture.lean#L45)
- Library (physical) [`sum_sqrt_mul_fidelity_le_fidelity_mixture`](../FQFP/CQM/Qudit/Error/FidelityConcavity.lean#L57)

## Exact trace distance and fidelity for perfectly distinguishable preparations

A single POVM reads every label with certainty. The same family of possibly mixed states encodes both priors.

**proved** — Trace distance equals half the sum of absolute differences of the weights. Root fidelity equals the sum of their geometric means.

- Proof (physical) [`distinguishableMixtures`](../audit/QuantumInformation.lean#L841)
- Library (physical) [`traceDistance_mixture_of_perfect`](../FQFP/CQM/Qudit/Measurement/DistinguishableMixture.lean#L48)
- Library (physical) [`fidelity_mixture_of_perfect`](../FQFP/CQM/Qudit/Measurement/DistinguishableMixture.lean#L60)

## Bures angle · Nielsen and Chuang, Exercises 9.17 and 9.18

The angle in radians is the arccosine of root fidelity. Trace distance uses half the trace norm.

**proved** — The angle is a metric bounded by π/2 and contracts under arbitrary channels. Trace distance is at most the sine of the angle and at least one minus its cosine.

- Proof (physical) [`fidelityAngle`](../audit/QuantumInformation.lean#L455)
- Library (physical) [`buresAngle_nonneg`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L48)
- Library (physical) [`buresAngle_le_pi_div_two`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L52)
- Library (physical) [`buresAngle_eq_zero_iff`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L61)
- Library (physical) [`buresAngle_comm`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L71)
- Library (physical) [`buresAngle_triangle`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L76)
- Library (physical) [`buresAngle_map_le`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L140)
- Library (physical) [`traceDistance_le_sin_buresAngle`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L92)
- Library (physical) [`buresAngle_le_arccos_one_sub_traceDistance`](../FQFP/CQM/Qudit/Error/BuresAngle.lean#L98)

## Worst-case angular error · Nielsen and Chuang, Exercise 9.22

Take the supremum of output angles over a common input density on a nonempty state space.

**proved** — A maximizing state exists. One minus the cosine of the maximum is the optimal root-fidelity error. The angular errors of two successive channel approximations add as an upper bound even when the systems change.

- Proof (physical) [`angleChaining`](../audit/QuantumInformation.lean#L467)
- Library (physical) [`isGreatest_angleError`](../FQFP/CQM/Qudit/Error/AngleError.lean#L51)
- Library (physical) [`approximates_iff_one_sub_cos_angleError_le`](../FQFP/CQM/Qudit/Error/AngleError.lean#L68)
- Library (physical) [`angleError_comp_le`](../FQFP/CQM/Qudit/Error/AngleError.lean#L86)

## Composition of uniform root-fidelity guarantees

The two steps have root fidelity at least 1 − ε and 1 − δ on every input to the respective step.

**proved** — Composite fidelity is at least the cosine of the sum of the two error angles capped at π/2. This remains valid for large error budgets.

- Proof (physical) [`composeFidelity`](../audit/QuantumInformation.lean#L479)
- Library (physical) [`comp`](../FQFP/CQM/Qudit/Error/AngleError.lean#L112)

## Angular and trace-distance bounds along a channel sequence

The systems may change at each step and the two initial densities may differ.

**proved** — The initial angle plus the sum of the step errors bounds the output angle for every finite length. Capping the sum including the initial angle at π/2 and taking the sine bounds output trace distance.

- Proof (physical) [`angularTrajectory`](../audit/QuantumInformation.lean#L490)
- Library (physical) [`buresAngle_trajectory_le`](../FQFP/CQM/Qudit/Error/AngleError.lean#L127)
- Library (physical) [`traceDistance_trajectory_le_sin`](../FQFP/CQM/Qudit/Error/AngleError.lean#L139)

## Angular error of amplitude damping with a reference

Compare a two-level amplitude damping channel of decay probability γ with the identity in the given energy basis.

**proved** — The worst-case angle is arccos √(1 − γ). Allowing entanglement with any untouched finite reference of positive dimension leaves this value unchanged.

- Proof (concrete) [`dampingAngle`](../audit/QuantumInformation.lean#L499)
- Library (concrete) [`angleError_amplitudeDamping`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L110)
- Library (concrete) [`angleError_amplitudeDamping_tensor_id`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L116)

## Purity and rank one · Nielsen and Chuang, Exercise 2.71

Purity is the real part of the trace of the squared density operator.

**proved** — In every finite dimension purity is at most one, with equality exactly for states represented by a unit vector.

- Proof (physical) [`purityCriterion`](../audit/QuantumInformation.lean#L419)
- Library (physical) [`purity_le_one`](../FQFP/CQM/Qudit/State/PurityCriterion.lean#L36)
- Library (physical) [`purity_eq_one_iff_isPure`](../FQFP/CQM/Qudit/State/PurityCriterion.lean#L41)

## Bloch ball geometry · Nielsen and Chuang, Exercise 2.72 and Eq. (9.20)

Use the closed unit ball in three real dimensions. The lower off-diagonal entry is (x + iy)/2.

**proved** — Each qubit density has unique coordinates. Purity is (1 + ‖r‖²)/2, pure states lie exactly on the sphere and trace distance is half the Euclidean separation.

- Proof (concrete) [`blochGeometry`](../audit/QuantumInformation.lean#L424)
- Library (concrete) [`density_blochVector`](../FQFP/CQM/Qudit/State/BlochCoordinates.lean#L61)
- Library (concrete) [`blochVector_density`](../FQFP/CQM/Qudit/State/BlochCoordinates.lean#L75)
- Library (concrete) [`purity_density`](../FQFP/CQM/Qudit/State/BlochCoordinates.lean#L88)
- Library (concrete) [`isPure_density_iff`](../FQFP/CQM/Qudit/State/BlochCoordinates.lean#L95)
- Library (concrete) [`traceDistance_eq_bloch`](../FQFP/CQM/Qudit/Error/Bloch.lean#L62)

## Diagonal qubit noise · Nielsen and Chuang, Problem 8.3, diagonal case

The fixed Bloch axes are X, Y and Z. The three real scale factors can have either sign.

**proved** — A channel scales all qubit densities by x, y and z along the respective axes exactly when |x + y| ≤ 1 + z and |x − y| ≤ 1 − z.

- Proof (concrete) [`diagonalQubitNoise`](../audit/PauliChannel.lean#L15)
- Library (concrete) [`exists_hasBlochScale_iff`](../FQFP/CQM/Qudit/Channel/Pauli.lean#L233)

## Recovering the distribution of Pauli errors

The four labels are I, X, Y and Z in that order. Zero weights are allowed.

**proved** — Every diagonal Bloch channel has a unique Pauli distribution. The four signed sums of the three scales, each offset by one and divided by four, recover its weights.

- Proof (concrete) [`pauliReconstruction`](../audit/PauliChannel.lean#L38)
- Library (concrete) [`existsUnique_pauli`](../FQFP/CQM/Qudit/Channel/Pauli.lean#L204)
- Library (concrete) [`eq_pauli_iff`](../FQFP/CQM/Qudit/Channel/Pauli.lean#L191)

## Isotropic scaling and qubit depolarization

The replacement probability p lies in [0, 1]. The uniform Bloch scale is an independent real parameter.

**proved** — Uniform scaling is physical exactly on [−1/3, 1]. Replacing the state by the maximally mixed qubit with probability p assigns probability p/4 to each of X, Y and Z.

- Proof (concrete) [`qubitIsotropicNoise`](../audit/PauliChannel.lean#L48)
- Library (concrete) [`exists_hasBlochScale_const_iff`](../FQFP/CQM/Qudit/Channel/Pauli.lean#L244)
- Library (concrete) [`depolarizing_eq_pauli_iff`](../FQFP/CQM/Qudit/Channel/Pauli.lean#L255)

## Optimal trace-distance contraction for amplitude damping

The computational basis is the energy basis. The decay probability γ ranges from zero to one inclusive.

**proved** — The least uniform factor for all pairs of qubit states is √(1 − γ). For positive γ all distinct pairs get closer and every initial state converges to the ground state.

- Proof (concrete) [`dampingContraction`](../audit/QuantumInformation.lean#L439)
- Library (concrete) [`traceDistance_amplitudeDamping_le`](../FQFP/CQM/Qudit/Error/AmplitudeDampingDistance.lean#L40)
- Library (concrete) [`exists_traceDistance_amplitudeDamping_eq`](../FQFP/CQM/Qudit/Error/AmplitudeDampingDistance.lean#L50)
- Library (concrete) [`strictlyContractive_amplitudeDamping`](../FQFP/CQM/Qudit/Error/AmplitudeDampingDistance.lean#L74)
- Library (concrete) [`tendsto_iterate_amplitudeDamping`](../FQFP/CQM/Qudit/Error/AmplitudeDampingDistance.lean#L81)

## Depolarizing noise · Nielsen and Chuang, Exercises 8.18, 8.19 and 9.12

The replacement probability p lies in [0, 1]. In dimension d the replacement term on an operator A is p tr(A) I/d.

**proved** — One finite random unitary channel realizes the formula on all operators. For any joint input the replacement branch preserves the reference marginal and removes correlations. Trace distances on the noisy system scale by 1 − p and no natural trace power increases.

- Proof (concrete) [`depolarizingNoise`](../audit/QuantumInformation.lean#L83)
- Library (concrete) [`isRandomUnitary_depolarizing`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L129)
- Library (concrete) [`depolarizing_apply`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L134)
- Library (concrete) [`map_depolarizing_tensor_id`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L204)
- Library (concrete) [`traceDistance_depolarizing`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L190)
- Library (concrete) [`trace_pow_depolarizing_le`](../FQFP/CQM/Qudit/Channel/Depolarizing.lean#L235)

## Amplitude damping and its environment · Nielsen and Chuang, Exercises 8.22 and 8.29

The energy basis lists the ground level first. The excited level decays with probability γ in [0, 1].

**proved** — The ground population gains γ times the excited population and both coherences scale by √(1 − γ). The channel is unital exactly at zero, degradable exactly for γ ≤ 1/2 and antidegradable exactly for γ ≥ 1/2.

- Proof (concrete) [`amplitudeDampingOrder`](../audit/QuantumInformation.lean#L103)
- Library (concrete) [`toMatrix_amplitudeDamping`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L73)
- Library (concrete) [`isUnital_amplitudeDamping_iff`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L114)
- Library (concrete) [`isDegradable_amplitudeDamping_iff`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L228)
- Library (concrete) [`isAntidegradable_amplitudeDamping_iff`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L236)

## Worst-case fidelity of amplitude damping · Nielsen and Chuang, Exercise 10.13

Use root fidelity and a decay probability γ in [0, 1]. Only the two-level system undergoes damping.

**proved** — The excited state attains the pure-input minimum √(1 − γ). The minimum over joint density states with any positive-dimensional finite reference is the same.

- Proof (concrete) [`amplitudeDampingMinimum`](../audit/QuantumInformation.lean#L120)
- Library (concrete) [`fidelity_amplitudeDamping_excited`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L83)
- Library (concrete) [`le_fidelity_amplitudeDamping`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L67)
- Library (concrete) [`isLeast_fidelity_amplitudeDamping_tensor_id`](../FQFP/CQM/Qudit/Error/AmplitudeDamping.lean#L99)

## Loss detection in a dual-rail qubit · Nielsen and Chuang, Exercise 8.23

Encode the logical basis as |01⟩ and |10⟩. The two rails undergo independent amplitude damping with equal loss probability γ in [0, 1].

**refuted** — Using the coherent sum in Eq. (8.115) as a single loss operator fails to preserve trace on the code for every positive γ. Complete damping already contradicts the proposed channel equality.

- Statement (concrete) [`dualRailOriginal`](../audit/QuantumInformation.lean#L141)
- Proof (concrete) [`refutesDualRailOriginal`](../audit/QuantumInformation.lean#L152)
- Library (concrete) [`not_tracePreserving_combined_dualRailLoss`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L167)

**corrected** — The vacuum test detects loss with probability γ and leaves the reference marginal intact. Acceptance preserves the entire encoded joint state with weight 1 − γ. No deterministic recovery corrects all logical states at positive γ.

- Statement (concrete) [`dualRailCorrected`](../audit/QuantumInformation.lean#L161)
- Proof (concrete) [`provesDualRailCorrected`](../audit/QuantumInformation.lean#L181)
- Library (concrete) [`dualRail_basis`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L53)
- Library (concrete) [`map_dualRailDamping_tensor_id`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L150)
- Library (concrete) [`dualRailDetector_branch`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L217)
- Library (concrete) [`not_corrects_dualRail`](../FQFP/CQM/Qudit/ErrorCorrection/DualRail.lean#L182)

## Phase damping as a random phase flip · Nielsen and Chuang, Exercises 8.27 and 8.29

The scattering probability is p in [0, 1]. The Z flip has probability (1 − √(1 − p)) / 2.

**proved** — A unitary change of Kraus labels relates the two families. Both implement the same unital channel, which preserves the diagonal and scales off-diagonal entries by √(1 − p).

- Proof (concrete) [`phaseDampingRepresentations`](../audit/QuantumInformation.lean#L191)
- Library (concrete) [`kraus_eq_of_isometry`](../FQFP/CQM/Qudit/Channel/KrausMixing.lean#L34)
- Library (concrete) [`phaseDampingMixing_unitary`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L121)
- Library (concrete) [`phaseDampingKraus_eq_mix`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L138)
- Library (concrete) [`isRandomUnitary_phaseDamping`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L181)
- Library (concrete) [`toMatrix_phaseDamping`](../FQFP/CQM/Qudit/Channel/PhaseDamping.lean#L65)

## Transverse and longitudinal relaxation rates · Nielsen and Chuang, Exercise 8.30

Rates are negative natural logarithms of the respective decay factors per unit step. Energy loss γ and scattering p lie in [0, 1), so both rates are finite.

**refuted** — The printed upper bound Γ₂ ≤ Γ₁/2 fails for γ = p = 1/2.

- Statement (physical) [`relaxationOriginal`](../audit/QuantumInformation.lean#L219)
- Proof (physical) [`refutesRelaxationOriginal`](../audit/QuantumInformation.lean#L224)
- Library (physical) [`half_longitudinalRate_lt`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L92)

**corrected** — Γ₂ = Γ₁/2 + Γφ ≥ Γ₁/2, strictly for p > 0. For γ > 0 the reciprocal times satisfy T₂ ≤ 2 T₁.

- Statement (physical) [`relaxationCorrected`](../audit/QuantumInformation.lean#L232)
- Proof (physical) [`provesRelaxationCorrected`](../audit/QuantumInformation.lean#L240)
- Library (physical) [`transverseRate_eq`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L76)
- Library (physical) [`half_longitudinalRate_le`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L85)
- Library (physical) [`half_longitudinalRate_lt`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L92)
- Library (physical) [`transverseTime_le`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L101)

## Qubit relaxation over successive time intervals · Nielsen and Chuang, Eq. (7.144)

The equilibrium state is the ground state. The longitudinal rate r, pure dephasing rate d and elapsed time t are nonnegative.

**proved** — A family of channels starts at the identity and composes by adding times. The excited population decays by exp(−rt) and both coherences decay by exp(−(r/2 + d)t).

- Proof (concrete) [`relaxationDynamics`](../audit/QuantumInformation.lean#L245)
- Library (concrete) [`relaxation_zero`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L139)
- Library (concrete) [`relaxation_add`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L143)
- Library (concrete) [`toMatrix_relaxation`](../FQFP/CQM/Qudit/Channel/Relaxation.lean#L123)

## Kraus freedom · Nielsen and Chuang, Theorem 8.2

The shorter family supplies the columns of the mixing matrix. Both families may contain zero or dependent operators.

**proved** — Two Kraus sums agree on all operators exactly when the larger family is an isometric mixing of the smaller. Input and output systems may differ.

- Proof (concrete) [`krausFreedom`](../audit/QuantumInformation.lean#L257)
- Library (concrete) [`kraus_eq_iff_exists_isometry`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L179)

## Minimum number of Kraus operators

Use the unnormalized Choi operator in any orthonormal input basis. An empty sum represents the zero operation.

**proved** — Every completely positive map has a linearly independent Kraus family of size equal to the Choi rank. No shorter family realizes the map on every operator.

- Proof (concrete) [`leastKrausCount`](../audit/QuantumInformation.lean#L267)
- Library (concrete) [`finrank_range_choi`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L91)
- Library (concrete) [`exists_minimal_kraus`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L143)
- Library (concrete) [`exists_kraus_iff`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L110)

## Minimum Stinespring environment dimension

Dilations use an isometry followed by a right partial trace. The environment ranges over standard systems of every natural dimension.

**proved** — The least environment dimension realizing a channel equals the rank of the Choi operator in any orthonormal input basis.

- Proof (concrete) [`leastEnvironmentDimension`](../audit/QuantumInformation.lean#L283)
- Library (concrete) [`finrank_range_choi`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L91)
- Library (concrete) [`nonempty_dilation_iff`](../FQFP/CQM/Qudit/Channel/KrausRank.lean#L207)

## Entanglement fidelity in one Kraus operator · Nielsen and Chuang, Problem 9.2

Use squared fidelity with a purification and the complex trace tr(ρ Eᵢ). The choice of Kraus family may depend on ρ.

**proved** — On any given finite set of Kraus labels, any selected label can carry the full fidelity. Every other trace vanishes and the action on all operators is unchanged.

- Proof (concrete) [`krausFidelityConcentration`](../audit/QuantumInformation.lean#L706)
- Library (concrete) [`exists_kraus_entanglementFidelity_eq`](../FQFP/CQM/Qudit/Error/EntanglementFidelity.lean#L135)

## Average fidelity of a quantum source · Nielsen and Chuang, Exercise 9.23

Average the squares of the root fidelities using the emission probabilities. The emitted states may be mixed.

**proved** — Entanglement fidelity of the mixture bounds the average from below. The average is at most one, with equality exactly when every positive-probability state is recovered.

- Proof (physical) [`ensembleFidelity`](../audit/QuantumInformation.lean#L721)
- Library (physical) [`entanglementFidelity_le_averageFidelity`](../FQFP/CQM/Qudit/Error/EnsembleFidelity.lean#L92)
- Library (physical) [`averageFidelity_le_one`](../FQFP/CQM/Qudit/Error/EnsembleFidelity.lean#L53)
- Library (physical) [`averageFidelity_eq_one_iff`](../FQFP/CQM/Qudit/Error/EnsembleFidelity.lean#L57)

## Perfect average fidelity with arbitrary entanglement fidelity

Emit either of two orthogonal basis states with equal probability. Apply a phase flip in that basis with probability p.

**proved** — Average squared fidelity stays at one for every p between zero and one. Entanglement fidelity of the mixture is exactly 1 − p, including both endpoints.

- Proof (concrete) [`phaseFlipFidelityGap`](../audit/QuantumInformation.lean#L732)
- Library (physical) [`averageFidelity_eq_one_iff`](../FQFP/CQM/Qudit/Error/EnsembleFidelity.lean#L57)
- Library (concrete) [`map_phaseFlip_eq_self_iff`](../FQFP/CQM/Qudit/Channel/BitFlip.lean#L84)
- Library (concrete) [`entanglementFidelity_eq_sum`](../FQFP/CQM/Qudit/Error/EntanglementFidelity.lean#L86)

## Schumacher compression for every ensemble of a block density

Source entropy is in nats. The memory budget for m uses is floor(m R) qubits. The error is one minus average squared fidelity.

**proved** — If S(ρ) < R log 2, then for every positive tolerance and every sufficiently long block, one code meets the tolerance for all finite ensembles whose mixture is the tensor power of ρ.

- Proof (concrete) [`ensembleCompression`](../audit/QuantumInformation.lean#L760)
- Library (physical) [`reliablyCompressible_of_vonNeumannEntropy_lt`](../FQFP/CQM/Qudit/Channel/Compression.lean#L185)
- Library (concrete) [`eventually_averageFidelity`](../FQFP/CQM/Qudit/Channel/Compression.lean#L165)

## From pure states in the support to entanglement fidelity

Loss is one minus squared fidelity. The input support is the range of its density operator.

**proved** — If every pure state supported on the input has loss at most η, the entanglement infidelity and the loss of every extension of the input are at most 3η/2.

- Proof (physical) [`subspaceFidelity`](../audit/QuantumInformation.lean#L774)
- Library (physical) [`le_entanglementFidelity_of_forall_pure`](../FQFP/CQM/Qudit/Error/SubspaceFidelity.lean#L113)
- Library (physical) [`le_fidelity_sq_tensor_id_of_forall_pure`](../FQFP/CQM/Qudit/Error/SubspaceFidelity.lean#L143)

## Uniform identity approximation with a reference

The approximation error ε uses root fidelity and satisfies ε ≤ 1. The square root of a negative lower bound is zero.

**proved** — A guarantee of at least 1 − ε on every input gives root fidelity at least √(1 − 3(1 − (1 − ε)²)/2) on every joint input with an untouched reference.

- Proof (physical) [`referenceFidelity`](../audit/QuantumInformation.lean#L788)
- Library (physical) [`tensor_id_of_id`](../FQFP/CQM/Qudit/Error/SubspaceFidelity.lean#L158)

## Exact entanglement fidelity and worst joint input for depolarization

The channel replaces the signal by the maximally mixed state with probability p in dimension d > 0.

**proved** — Entanglement fidelity equals 1 − p + p Tr(ρ²)/d. Joint squared fidelity is at least 1 − p + p/d² for any reference and attains that value with a reference of dimension d.

- Proof (concrete) [`depolarizingFidelity`](../audit/QuantumInformation.lean#L798)
- Library (concrete) [`entanglementFidelity_depolarizing`](../FQFP/CQM/Qudit/Error/Depolarizing.lean#L41)
- Library (concrete) [`le_fidelity_sq_depolarizing_tensor_id`](../FQFP/CQM/Qudit/Error/Depolarizing.lean#L69)
- Library (concrete) [`isLeast_fidelity_sq_depolarizing_tensor_id`](../FQFP/CQM/Qudit/Error/Depolarizing.lean#L84)

## Sharpness of the subspace fidelity bound

The signal is a single qubit and p is the replacement probability.

**proved** — Every pure input loses p/2 in squared fidelity. The maximally mixed input has entanglement infidelity 3p/4, attaining the factor 3/2 for every positive p.

- Proof (concrete) [`subspaceFidelitySharp`](../audit/QuantumInformation.lean#L812)
- Library (concrete) [`fidelity_sq_depolarizing_pure`](../FQFP/CQM/Qudit/Error/Depolarizing.lean#L62)
- Library (concrete) [`entanglementFidelity_depolarizing`](../FQFP/CQM/Qudit/Error/Depolarizing.lean#L41)

## Quantum Fano inequality · Nielsen and Chuang, Theorem 12.9

Entropies are in nats. The entanglement fidelity F is the sum of squared moduli of the Kraus expectations. The dilation may be chosen independently.

**proved** — The environment entropy is at most h(F) + (1 − F) log(m − 1) for both m = d² and m = d rank(ρ). In dimension one the error probability vanishes.

- Proof (concrete) [`quantumFano`](../audit/QuantumInformation.lean#L294)
- Library (concrete) [`entanglementFidelity_eq_sum`](../FQFP/CQM/Qudit/Error/EntanglementFidelity.lean#L86)
- Library (physical) [`entropyExchange_eq`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Exchange.lean#L55)
- Library (concrete) [`entropyExchange_le_binEntropy_add`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Fano.lean#L104)
- Library (concrete) [`entropyExchange_le_binEntropy_add_of_rank`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Fano.lean#L113)

## Entropy exchange under mixing · Nielsen and Chuang, Exercise 12.13

The first channel has probability p, including both endpoints. All three dilations may have different environments.

**proved** — The entropy of the mixture's environment is at least the weighted mean of the two environment entropies for the same input.

- Proof (physical) [`binaryExchange`](../audit/ChannelMixture.lean#L18)
- Library (physical) [`entropyExchange_eq`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Exchange.lean#L55)
- Library (physical) [`le_entropyExchange_mix`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeMixture.lean#L99)

## Entropy exchange for a finite channel distribution

The label is hidden and may have zero probability. Entropies are in nats.

**proved** — Mixing commutes with adjoining a reference even on correlated inputs. The increase in exchange entropy over the branch average lies between zero and the Shannon entropy of the label.

- Proof (physical) [`finiteExchange`](../audit/ChannelMixture.lean#L29)
- Library (physical) [`mixtureOfDistribution_tensor`](../FQFP/CQM/Qudit/Channel/Mixture.lean#L64)
- Library (physical) [`mixtureOfDistribution_map`](../FQFP/CQM/Qudit/Channel/Mixture.lean#L58)
- Library (physical) [`sum_entropyExchange_le_mixture`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeMixture.lean#L52)
- Library (physical) [`entropyExchange_mixture_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeMixture.lean#L59)

## Maximal entropy exchange gain and branch discrimination

The probe is any purification of the input. The measurement acts jointly on the output and the untouched reference.

**proved** — Mixing channels increases entropy exchange over the weighted mean by the full label entropy exactly when the measurement can identify every positive-weight branch with certainty.

- Proof (physical) [`exchangeUpperEndpoint`](../audit/EntropyEquality.lean#L108)
- Library (physical) [`entropyExchange_mixture_eq_add_iff_perfect`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeEquality.lean#L46)
- Library (physical) [`holevoChi_eq_shannonEntropy_iff_perfect`](../FQFP/CQM/Qudit/Entropy/Holevo/Orthogonal.lean#L158)

## Equality in concavity of entropy exchange

The input is the marginal of an arbitrary pure probe. The right reference is retained for comparison.

**proved** — Exchange entropy equals the weighted mean exactly when all positive-weight channels produce the same joint output on the probe.

- Proof (physical) [`exchangeEquality`](../audit/EntropyEquality.lean#L44)
- Library (physical) [`entropyExchange_mixture_eq_iff`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeEquality.lean#L33)

## Channel identification and strict entropy exchange

The input marginal has full support. The reference dimension is unrestricted.

**proved** — Two channels agree on the joint pure probe exactly when they are equal. Every interior mixture of distinct channels has exchange entropy strictly above the weighted mean.

- Proof (concrete) [`fullSupportExchange`](../audit/EntropyEquality.lean#L57)
- Library (concrete) [`ext_map_purification`](../FQFP/CQM/Qudit/Channel/Purification.lean#L30)
- Library (concrete) [`entropyExchange_mixture_eq_iff_of_isStrictlyPositive`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeEquality.lean#L59)
- Library (concrete) [`lt_entropyExchange_mix`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeEquality.lean#L72)

## A pure probe can miss a qubit reset

The reset prepares the computational zero state, which is also the input.

**proved** — Identity and reset are distinct channels. Each channel and every binary mixture of them have zero entropy exchange on this input.

- Proof (concrete) [`pureResetExchange`](../audit/EntropyEquality.lean#L71)
- Library (physical) [`entropyExchange_pure`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Exchange.lean#L156)
- Library (physical) [`mix_map`](../FQFP/CQM/Qudit/Channel/Mixing.lean#L60)

## Coherent information and capacity of a channel mixture

Every branch uses the same input. Information is in nats and capacity is in qubits per use.

**proved** — Hiding the channel choice reduces coherent information by at most the label entropy. Subtracting that entropy from the branch average and dividing by log 2 gives a capacity lower bound.

- Proof (physical) [`channelChoiceRate`](../audit/ChannelMixture.lean#L44)
- Library (physical) [`coherentInfo_mixture_bounds`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeMixture.lean#L79)
- Library (physical) [`le_quantumCapacity_mixture`](../FQFP/CQM/Qudit/Channel/Capacity/Mixture.lean#L29)

## Capacity lower bound for random unitary channels

The input dimension is positive. The channel uses the given distribution over unitaries.

**proved** — The base-two logarithm of the input dimension minus the Shannon entropy of the unitary choice in bits lower-bounds the capacity in qubits per use.

- Proof (concrete) [`randomUnitaryRate`](../audit/ChannelMixture.lean#L56)
- Library (concrete) [`le_quantumCapacity_randomUnitary`](../FQFP/CQM/Qudit/Channel/Capacity/Mixture.lean#L45)

## Entropy exchange under composition · Nielsen and Chuang, Exercise 12.15

Each channel and the composite may have independently chosen dilations. The second channel receives the output of the first.

**proved** — Each of the three environment entropies is at most the sum of the other two, even when the channels change dimension.

- Proof (physical) [`exchangeTriangle`](../audit/QuantumInformation.lean#L308)
- Library (physical) [`entropyExchange_eq`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Exchange.lean#L55)
- Library (physical) [`entropyExchange_triangle`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ExchangeTriangle.lean#L58)

## Coherent information and capacity from a recovery test

F is the squared root fidelity of a purification after a round trip. Entropies use natural logs and capacity is in qubits per use.

**proved** — Subtract twice the input-rank Fano bound from the input entropy to lower-bound coherent information. Dividing by log 2 gives a lower bound on the original channel's operational quantum capacity.

- Proof (concrete) [`recoveryRate`](../audit/QuantumInformation.lean#L321)
- Library (physical) [`entanglementFidelity_eq_of_purification`](../FQFP/CQM/Qudit/Error/EntanglementFidelity.lean#L99)
- Library (concrete) [`sub_coherentInfo_le_of_recovery`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L51)
- Library (concrete) [`le_quantumCapacity_of_recovery_fidelity`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L60)

## Fixed-length source coding · Nielsen and Chuang, Theorem 12.4

Draw n independent symbols from a finite law, allowing zeros. Use ⌊nR⌋ bits at a nonnegative rate R. Success means exact recovery of the whole block.

**proved** — Above the entropy in bits some family of codes has success tending to one. Below it every family has success tending to zero. The boundary is excluded.

- Proof (physical) [`sourceCoding`](../audit/ClassicalCoding.lean#L30)
- Library (physical) [`exists_reliable_sourceCode`](../FQFP/CQM/Qudit/Classical/SourceCoding.lean#L117)
- Library (physical) [`tendsto_successProbability_zero`](../FQFP/CQM/Qudit/Classical/SourceCoding.lean#L100)

## Variable-length source coding · Nielsen and Chuang, Exercise 12.5

Count all output bits, including the flag. The encoder must distinguish every block, even those of probability zero.

**proved** — At every rate R above entropy in bits, all sufficiently long blocks have an injective binary encoding of expected length at most nR.

- Proof (physical) [`variableLengthCoding`](../audit/ClassicalCoding.lean#L42)
- Library (physical) [`eventually_exists_lossless_code`](../FQFP/CQM/Qudit/Classical/VariableLength.lean#L84)

## Shannon’s noisy channel coding theorem · Nielsen and Chuang, Theorem 12.7

The finite input alphabet is nonempty. Use independent channel noise, ⌈2ⁿᴿ⌉ messages, a total decoder and the maximum conditional block error.

**proved** — The supremum of rates with vanishing error equals the attained maximum of single-use mutual information in nats divided by log 2.

- Proof (physical) [`channelCoding`](../audit/ClassicalCoding.lean#L48)
- Library (physical) [`operationalCapacity_eq_capacity_div`](../FQFP/CQM/Qudit/Classical/ChannelCoding.lean#L76)
- Library (physical) [`exists_mutualInfo_eq_capacity`](../FQFP/CQM/Qudit/Classical/MutualInformation.lean#L150)
- Library (physical) [`mutualInfo_le_capacity`](../FQFP/CQM/Qudit/Classical/MutualInformation.lean#L141)

## Binary erasures and flips · Nielsen and Chuang, Exercise 12.9

The erasure flag is distinct from both bits. The noise probability p ranges from zero to one. Binary entropy h uses natural logarithms.

**proved** — The operational rates in bits per use are 1 − p for erasure and 1 − h(p) / log 2 for symmetric flips.

- Proof (physical) [`binaryRates`](../audit/ClassicalCoding.lean#L70)
- Library (physical) [`operationalCapacity_binaryErasure`](../FQFP/CQM/Qudit/Classical/BinaryChannels.lean#L75)
- Library (physical) [`operationalCapacity_binarySymmetric`](../FQFP/CQM/Qudit/Classical/BinaryChannels.lean#L112)

## Is erasure always better than a flip? · Nielsen and Chuang, Exercise 12.9

Compare operational capacities at the same noise probability p.

**refuted** — At p = 1 deterministic inversion transmits one bit per use and complete erasure transmits none. The unrestricted strict comparison fails.

- Statement (physical) [`erasureComparison`](../audit/ClassicalCoding.lean#L76)
- Proof (physical) [`refutesErasureComparison`](../audit/ClassicalCoding.lean#L81)
- Library (physical) [`operationalCapacity_erasure_lt_binarySymmetric_one`](../FQFP/CQM/Qudit/Classical/BinaryChannels.lean#L133)

**corrected** — For 0 < p ≤ 1/2, the binary erasure channel has strictly larger capacity than the binary symmetric channel.

- Statement (physical) [`erasureComparisonRestricted`](../audit/ClassicalCoding.lean#L85)
- Proof (physical) [`provesErasureComparisonRestricted`](../audit/ClassicalCoding.lean#L90)
- Library (physical) [`operationalCapacity_binarySymmetric_lt_erasure`](../FQFP/CQM/Qudit/Classical/BinaryChannels.lean#L118)

## Channels in series · Nielsen and Chuang, Exercise 12.10

The second memoryless channel acts on the first channel’s output. Measure both rates per use of the cascade.

**proved** — The operational capacity of the cascade is bounded by the smaller of the two individual capacities.

- Proof (physical) [`channelCascade`](../audit/ClassicalCoding.lean#L59)
- Library (physical) [`capacity_comp_le_min`](../FQFP/CQM/Qudit/Classical/DataProcessing.lean#L132)
- Library (physical) [`operationalCapacity_eq_capacity_div`](../FQFP/CQM/Qudit/Classical/ChannelCoding.lean#L76)

## Amplitude amplification · Nielsen and Chuang, §6.1 and Problem 6.2

Start with a pure state and let p be its initial probability of passing a projective test. Negate the passing subspace before reflecting about the input.

**proved** — After k calls the same test succeeds with probability sin²((2k + 1) arcsin √p), including p = 0 and p = 1.

- Proof (concrete) [`amplification`](../audit/Query.lean#L21)
- Library (concrete) [`amplification_probability`](../FQFP/QuantumProgram/Query/Amplification.lean#L202)

## Grover search · Nielsen and Chuang, Exercise 6.4

Prepare the uniform state on N basis labels. The number M of marked labels is known and lies between 1 and N.

**proved** — One count k ≤ (π/4)√(N/M) works for every M-element set. Measuring after k queries and diffusions finds a marked label with probability at least 1/2.

- Proof (concrete) [`groverUpper`](../audit/Query.lean#L45)
- Library (concrete) [`grover_success`](../FQFP/QuantumProgram/Query/Grover.lean#L86)

## Multi-target search lower bound · Nielsen and Chuang, Exercise 6.17

Use a phase oracle on N labels with the same initial pure state and unitary schedule for every M-element marked set. Measure in the search basis.

**proved** — Success at least 1/2 on every such set requires at least (√(N/(2M)) − 1)/2 calls for 1 ≤ M ≤ N.

- Proof (concrete) [`groverLower`](../audit/Query.lean#L54)
- Library (concrete) [`search_lower_bound`](../FQFP/QuantumProgram/Query/LowerBound.lean#L131)

## Continuous-time search · Nielsen and Chuang, Exercise 6.11

Set ℏ = 1 and add the projector onto the uniform preparation to the projector onto all marked labels.

**proved** — Starting from the uniform state with M > 0 solutions among N labels, evolution for time (π/2)√(N/M) gives total marked probability one.

- Proof (concrete) [`continuousSearch`](../audit/Query.lean#L102)
- Library (concrete) [`continuous_search`](../FQFP/QuantumProgram/Query/Continuous.lean#L221)

## Acceptance polynomials · Nielsen and Chuang, §6.7

Use k XOR queries with a finite workspace. The initial state, intervening gates and accepted set of basis outcomes are fixed for every Boolean input.

**proved** — A single real multilinear polynomial of total degree at most 2k gives the acceptance probability on the entire Boolean cube.

- Proof (concrete) [`queryDegree`](../audit/Query.lean#L144)
- Library (concrete) [`probability_polynomial`](../FQFP/QuantumProgram/Query/Polynomial.lean#L105)

## Zero-error OR · Nielsen and Chuang, Exercise 6.20

Decode a fixed group of basis outcomes as zero. Its probability is zero whenever any input bit is set and greater than 1/2 on the all-zero input.

**proved** — Every fixed-length XOR query algorithm meeting these conditions uses at least as many calls as there are input bits.

- Proof (concrete) [`zeroErrorOR`](../audit/Query.lean#L154)
- Library (concrete) [`zeroError_or`](../FQFP/QuantumProgram/Query/ZeroError.lean#L33)

## Grover rotation · Nielsen and Chuang, §6.1

Normalize the unmarked and marked components of the preparation in that order. Both components are nonzero.

**proved** — The two directions are orthonormal. The product of reflections rotates arbitrary complex coordinates by twice the arcsine of the marked norm.

- Proof (concrete) [`groverRotation`](../audit/Query.lean#L34)
- Library (concrete) [`orthonormal_directions`](../FQFP/QuantumProgram/Query/Amplification.lean#L149)
- Library (concrete) [`rotation_matrix`](../FQFP/QuantumProgram/Query/Amplification.lean#L162)

## Average-case search · Nielsen and Chuang, Exercises 6.16–6.17

Use the same preparation and gates for all M-element target sets, with 1 ≤ M ≤ N.

**proved** — Mean success at least p over those sets requires at least (√(pN/M) − 1)/2 calls.

- Proof (concrete) [`groverAverage`](../audit/Query.lean#L64)
- Library (concrete) [`search_lower_bound_of_average`](../FQFP/QuantumProgram/Query/LowerBound.lean#L88)

## Average-case singleton search · Nielsen and Chuang, Exercise 6.16

Take a uniform prior over the N possible marked labels, with N ≥ 21.

**proved** — If the sum of the N individual success probabilities is at least N/2, then at least √N/8 calls are necessary.

- Proof (concrete) [`singletonAverage`](../audit/Query.lean#L74)
- Library (concrete) [`search_lower_bound_of_average`](../FQFP/QuantumProgram/Query/LowerBound.lean#L88)

## Coherent continuous search · Nielsen and Chuang, Exercise 6.11

Use the rank-one target projector plus the projector onto the uniform preparation, with ℏ = 1.

**proved** — At time (π/2)√(N/M) the density equals the pure state of the uniform solution vector, with amplitudes 1/√M on solutions and zero elsewhere.

- Proof (concrete) [`continuousTarget`](../audit/Query.lean#L113)
- Library (concrete) [`solution_amplitude`](../FQFP/QuantumProgram/Query/Continuous.lean#L182)
- Library (concrete) [`continuousRun_eq_rankOne`](../FQFP/QuantumProgram/Query/Continuous.lean#L196)
- Library (concrete) [`continuous_solution`](../FQFP/QuantumProgram/Query/Continuous.lean#L204)

## Direct coupling · Nielsen and Chuang, Exercise 6.12, part 1

Use two unit vectors with real overlap and the sum of the two cross terms as Hamiltonian.

**proved** — Evolution for time π/2 transfers the initial density exactly to the target density. This is a physical time, with no simulation cost claim.

- Proof (concrete) [`directCoupling`](../audit/Query.lean#L127)
- Library (concrete) [`coupling_transfer`](../FQFP/QuantumProgram/Query/Continuous.lean#L155)

## Amplitude polynomials · Nielsen and Chuang, §6.7

Fix the basis label, preparation and gate schedule of a bit query algorithm with workspace.

**proved** — A complex polynomial of total degree at most k gives the amplitude on every Boolean input after k calls.

- Proof (concrete) [`queryAmplitude`](../audit/Query.lean#L137)
- Library (concrete) [`complex_amplitude_polynomial`](../FQFP/QuantumProgram/Query/Polynomial.lean#L86)

## Exact search · Nielsen and Chuang, Exercise 6.10

For initial marked norm a > 0, each step evolves under the target projector and then the preparation projector, both for time t.

**proved** — Some 0 < t ≤ π and positive integer k < π/(4a) + 1 give exactly the density of the normalized marked component after k steps.

- Proof (concrete) [`matchedSearch`](../audit/Query.lean#L92)
- Library (concrete) [`exact_search`](../FQFP/QuantumProgram/Query/Exact.lean#L180)

## Hermitian majorization · Nielsen and Chuang, Theorem 12.13

The matrices are Hermitian over a real or complex scalar field. Their eigenvalues may have either sign.

**proved** — Equality of the spectral sums and all top-k inequalities characterize membership in the convex hull of the second matrix’s unitary orbit.

- Proof (concrete) [`hermitianMixing`](../audit/QuantumInformationBounds.lean#L25)
- Library (concrete) [`majorize_iff_exists_sum_smul_unitary_conj`](../FQFP/Analysis/Matrix/HermitianMajorization.lean#L174)

## Conditional entropy · Nielsen and Chuang, Theorem 11.16

Use S(A|B) = S(AB) − S(B) in nats. The marginal states may be singular.

**proved** — Subadditivity holds in the first argument, in the conditioning argument and jointly for S(AB|CD) compared with S(A|C) + S(B|D).

- Proof (physical) [`conditionalSubadditivity`](../audit/QuantumInformationBounds.lean#L36)
- Library (physical) [`conditionalEntropy_subadditive_first`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalSubadditivity.lean#L43)
- Library (physical) [`conditionalEntropy_subadditive_second`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalSubadditivity.lean#L113)
- Library (physical) [`conditionalEntropy_subadditive_joint`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalSubadditivity.lean#L52)

## Conditional strong subadditivity · Nielsen and Chuang, Problem 11.4(1)

Registers appear in order ABDC. All four entropies are conditioned on D.

**proved** — S(ABC|D) + S(B|D) ≤ S(AB|D) + S(BC|D) for every joint state.

- Proof (physical) [`conditionalStrongSubadditivity`](../audit/QuantumInformationBounds.lean#L54)
- Library (physical) [`conditionalEntropy_strongSubadditivity`](../FQFP/CQM/Qudit/Entropy/VonNeumann/ConditionalSubadditivity.lean#L63)

## One-way LOCC reduction · Nielsen and Chuang, Proposition 12.14

The input and target are pure. Bob’s initial and final system agree. The finite protocol may change intermediate systems.

**proved** — If the unread channel achieves the conversion, one measurement by Alice and a unitary on Bob’s side for each message succeed on every possible outcome.

- Proof (physical) [`singleMessageConversion`](../audit/QuantumInformationBounds.lean#L63)
- Library (physical) [`oneWay`](../FQFP/CQM/Qudit/ResourceTheory/OneWay.lean#L147)

## Resolved one-way LOCC · Nielsen and Chuang, Proposition 12.14

The input is pure. Each local measurement has one Kraus operator per outcome. Bob retains his system.

**proved** — A deterministic conversion to any stated target admits a normalized family of measurement operators on Alice’s side and a unitary correction for each message.

- Proof (concrete) [`resolvedSingleMessage`](../audit/QuantumInformationBounds.lean#L75)
- Library (concrete) [`exists_oneWay_of_resolved`](../FQFP/CQM/Qudit/ResourceTheory/OneWay.lean#L256)

## Boundary of the one-way reduction for general instruments

Allow an unobserved Kraus choice in Bob’s local operation. The one-way correction is still unitary.

**proved** — From a pure product, LOCC can replace Bob’s qubit by the maximally mixed state. No one-way protocol with unitary corrections achieves this deterministic target.

- Proof (concrete) [`localReplacementObstruction`](../audit/QuantumInformationBounds.lean#L88)
- Library (physical) [`loccConvertible_tensor`](../FQFP/CQM/Qudit/ResourceTheory/LOCCEmbedding.lean#L55)
- Library (physical) [`majorize`](../FQFP/CQM/Qudit/ResourceTheory/OneWay.lean#L107)
- Library (physical) [`vonNeumannEntropy_le`](../FQFP/CQM/Qudit/Entropy/VonNeumann/Unital.lean#L38)

## Teleportation with a merged message · Nielsen and Chuang, Problem 8.2

Alice reports a function of her private outcomes. The shared state may be mixed.

**proved** — The probability times Bob’s conditional density equals the sum of the unnormalized outputs for that label. Only the total probability must be positive.

- Proof (concrete) [`teleportationLabel`](../audit/QuantumInformationBounds.lean#L106)
- Library (physical) [`teleportationInduced_coarseGrain`](../FQFP/CQM/Qudit/Teleportation/Resource.lean#L71)
- Library (concrete) [`probability_smul_conditional`](../FQFP/CQM/Qudit/Measurement/Instrument.lean#L117)
- Library (concrete) [`branch_coarseGrain`](../FQFP/CQM/Qudit/Measurement/CoarseGrain.lean#L64)

## Reversibility of a teleportation outcome · Nielsen and Chuang, equation (8.189)

Bob chooses one recovery channel per label before the input is quantified.

**proved** — A recoverable outcome induces an injective normalized state map on the inputs for which that outcome is possible.

- Proof (physical) [`teleportationInjective`](../audit/QuantumInformationBounds.lean#L117)
- Library (physical) [`injective`](../FQFP/CQM/Qudit/Teleportation/Resource.lean#L105)

## Teleportation with an imperfect Bell pair · Nielsen and Chuang, Problem 8.2

Use root fidelity and the standard Bell measurement and corrections. Average over the corrected outcomes.

**proved** — For every input qubit the output fidelity with that input is at least the shared state’s fidelity with the ideal Bell pair.

- Proof (physical) [`noisyBellTeleportation`](../audit/QuantumInformationBounds.lean#L128)
- Library (physical) [`teleportation_fidelity_of_resource`](../FQFP/QuantumProgram/Examples/TeleportationLOCC.lean#L146)
- Library (physical) [`fidelity_le_teleportationWithResource`](../FQFP/CQM/Qudit/Teleportation/Resource.lean#L135)
- Library (physical) [`teleportationWithResource_eq_id`](../FQFP/CQM/Qudit/Teleportation/Resource.lean#L120)

## Amplitude-damping master equation · Nielsen and Chuang, Problem 8.1

Use the ground state as the first basis vector. The real-time extension acts on arbitrary complex two-by-two matrices.

**proved** — The trajectory starts at the given matrix. Its derivative transfers excited population to the ground level at rate r and damps both coherences at rate r/2.

- Proof (concrete) [`spontaneousEmission`](../audit/QuantumInformationBounds.lean#L135)
- Library (concrete) [`amplitudeDampingFlow_zero`](../FQFP/CQM/Qudit/Channel/AmplitudeDampingMasterEquation.lean#L63)
- Library (concrete) [`hasDerivAt_amplitudeDampingFlow`](../FQFP/CQM/Qudit/Channel/AmplitudeDampingMasterEquation.lean#L75)
- Library (concrete) [`amplitudeDampingGenerator_eq`](../FQFP/CQM/Qudit/Channel/AmplitudeDampingMasterEquation.lean#L46)

## Amplitude damping as a channel · Nielsen and Chuang, Problem 8.1

The rate and time are nonnegative. The decay probability is 1 − exp(−rt).

**proved** — The two Kraus operators satisfy completeness and give the differential equation’s solution on every operator in the chosen orthonormal basis.

- Proof (concrete) [`spontaneousEmissionKraus`](../audit/QuantumInformationBounds.lean#L145)
- Library (concrete) [`amplitudeDampingKraus_normalized`](../FQFP/CQM/Qudit/Channel/AmplitudeDamping.lean#L58)
- Library (concrete) [`toMatrix_amplitudeDamping_eq_flow`](../FQFP/CQM/Qudit/Channel/AmplitudeDampingMasterEquation.lean#L91)

## Typical subspaces · Nielsen and Chuang, Theorem 12.5

Use nats, block length N = n + 1 and positive width δ per copy. Rank means the dimension of the projector range.

**proved** — Eventually the typical weight is at least 1 − ε and the rank lies between (1 − ε) exp(N(S − δ)) and exp(N(S + δ)). Every projection of rank at most exp(NR) has weight below ε for fixed R < S.

- Proof (concrete) [`typicalRankAndConverse`](../audit/QuantumInformationBounds.lean#L157)
- Library (concrete) [`eventually_typicalSubspace_bounds`](../FQFP/CQM/Qudit/Entropy/VonNeumann/TypicalSubspace.lean#L131)
- Library (concrete) [`eventually_expectation_projection_lt`](../FQFP/CQM/Qudit/Entropy/VonNeumann/TypicalSubspace.lean#L148)

## Entropy balance under perfect correction · Nielsen and Chuang, Exercise 12.16

Recovery restores the joint state with the input's purifying reference. No assumption is made on other inputs.

**proved** — The entropy increase from noise equals the recovery's entropy exchange on the noisy state. The original channel's coherent information equals the input entropy.

- Proof (physical) [`perfectRecoveryEntropy`](../audit/QuantumInformation.lean#L336)
- Library (physical) [`coherentInfo_eq_of_entanglementFidelity_eq_one`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L70)
- Library (physical) [`entropy_balance_of_entanglementFidelity_eq_one`](../FQFP/CQM/Qudit/Channel/Capacity/Recovery.lean#L79)
