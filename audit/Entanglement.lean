/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.ResourceTheory.Entanglement
import FQFP.CQM.Qudit.ResourceTheory.Catalysis
import FQFP.CQM.Qudit.ResourceTheory.SchmidtMajorization
import FQFP.QuantumProgram.Examples.TeleportationTranscript

/-! # Check the resource assumptions and observable consequences of local protocols -/

open CategoryTheory MonoidalCategory Qudit QuantumProgram

namespace FQFP.Audit

variable {A B C D : Qudit}

/-- A deterministic conversion cannot create entanglement from a separable input. -/
theorem localProtocolPreservesSeparable (P : LOCCProtocol A B C D) {ρ : Density (A ⊗ B)}
    {σ : Density (C ⊗ D)} (h : P.Transforms ρ σ) (hρ : ρ.IsSeparable) :
    σ.IsSeparable :=
  h.isSeparable hρ

/-- After discarding the transcript, the states obtainable without shared resources
are precisely the finite convex mixtures of product states. -/
theorem localPreparation (ρ : Density (A ⊗ B)) :
    (∃ P : LOCCProtocol (𝟙_ Qudit) (𝟙_ Qudit) A B,
      P.toChannel.map (Density.tensorUnit.tensor Density.tensorUnit) = ρ) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (σ : ι → Density A) (τ : ι → Density B),
      Density.mixture w hw hs (fun i => (σ i).tensor (τ i)) = ρ :=
  ρ.isSeparable_iff_exists_LOCC_preparation.symm.trans ρ.isSeparable_iff_exists_mixture

/-- The order on the minimum divergence is checked directly on the two infima.
Neither infimum presupposes a common local dimension. -/
theorem localProtocolEntanglementBound (P : LOCCProtocol A B C D) {ρ : Density (A ⊗ B)}
    {σ : Density (C ⊗ D)} (h : P.Transforms ρ σ) :
    (⨅ τ : {τ : Density (C ⊗ D) // τ.IsSeparable}, σ.relativeEntropy τ.val) ≤
      ⨅ τ : {τ : Density (A ⊗ B) // τ.IsSeparable}, ρ.relativeEntropy τ.val := by
  have he := ENNReal.coe_le_coe.mpr h.relativeEntropyEntanglement_le
  rw [Density.relativeEntropyEntanglement, Density.relativeEntropyEntanglement,
    FreeStateSet.coe_relativeEntropy, FreeStateSet.coe_relativeEntropy] at he
  exact he

/-- The initial Bell pair cannot itself be generated from any separable input,
even when the classical transcript is discarded. -/
theorem noLocalBellPreparation (P : LOCCProtocol A B Qubit Qubit)
    {ρ : Density (A ⊗ B)} (hρ : ρ.IsSeparable) : P.toChannel.map ρ ≠ bellDensity := by
  intro he
  have h := he ▸ P.isSeparable_map hρ
  have hp := (Density.isSeparable_pure_iff_isPure_partialTraceRight
    (UnitState.ofBasis bellBasis 0)).mp h
  have hz : bellDensity.partialTraceRight.vonNeumannEntropy = 0 :=
    (Density.vonNeumannEntropy_eq_zero_iff _).mpr hp
  rw [bellDensity_partialTraceRight, Density.vonNeumannEntropy_maximallyMixed] at hz
  exact (Real.log_pos (by simp [Qubit])).ne' hz

/-- Supplying the shared pair explicitly, Alice has four equally likely results.
Bob's prescribed correction restores the input on each of them. -/
theorem teleportationByLocalOperations (ρ : Density Qubit) :
    let shared := (ρ.tensor bellDensity).map (α_ Qubit Qubit Qubit).inv
    let M := localBellMeasurement.tensorRight (QuantumChannel.id Qubit)
    (∀ i, M.probability shared i = 1 / 4) ∧
      ∀ i (hi : 0 < M.probability shared i),
        ((QuantumChannel.id (𝟙_ Qudit)).tensor (QuantumChannel.ofIsometry (corrections i))).map
          (M.conditional shared i hi) = Density.tensorUnit.tensor ρ :=
  ⟨probability_teleportationLOCC ρ, teleportationLOCC_transforms ρ⟩

/-- The induced channel acts as the identity even on inputs entangled with a reference. -/
theorem teleportationPreservesReference (R : Qudit) (ρ : Density (Qubit ⊗ R)) :
    let Φ := (QuantumChannel.ofIsometry (λ_ Qubit).hom).comp
      (teleportationLOCC.toChannel.comp
        (QuantumChannel.ofIsometry (attachTeleportationResource Qubit bellState)))
    (Φ.tensor (QuantumChannel.id R)).map ρ = ρ :=
  teleportationLOCC_tensor_map R ρ

/-- Alice's second label has weight zero. No correctness assumption is needed on
its continuation, even if it would replace Bob's output. -/
theorem zeroWeightLabel (ρ : Density A) (σ : Density B) (τ : Density C) (Q : LOCCProtocol C B C B) :
    let M := (POVM.ofDistribution A (.single (0 : Fin 2))).measurePrepareInstrument (fun _ => τ)
    let P := LOCCProtocol.aliceMeasure 2 M fun i => if i = 0 then .terminal else Q
    P.Transforms (ρ.tensor σ) (τ.tensor σ) := by
  intro M P i hi
  have he : i = 0 := by
    by_contra h
    rw [Instrument.probability_tensorRight] at hi
    simp [M, Instrument.probability, POVM.measurePrepareInstrument_branch, POVM.ofDistribution,
      Convexity.StdSimplex.weights_single, Finsupp.single_apply, h, Operator.trace] at hi
  subst i
  simp only [↓reduceIte, LOCCProtocol.Ensures, Instrument.conditional_tensorRight,
    QuantumChannel.map_id]
  exact congrArg (·.tensor σ) (M.conditional_eq_of_branch_eq_smul ρ _ _
    (POVM.measurePrepareInstrument_branch _ _ _ _))

/-- Arbitrary noise used to make an input separable can be passed through the
unread channel at the same mixing ratio. -/
theorem localRobustnessBound (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B)) :
    (P.toChannel.map ρ).entanglementRobustness ≤ ρ.entanglementRobustness :=
  P.entanglementRobustness_map_le ρ

/-- Every deterministic conversion is checked on all possible transcripts. The same
instrument, summed over these transcripts, implements the protocol channel. -/
theorem recordedLocalProtocol (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B))
    (R : Density (C ⊗ D) → Prop) :
    P.toInstrument.toChannel = P.toChannel ∧
      (P.Ensures ρ R ↔ ∀ t (ht : 0 < P.toInstrument.probability ρ t),
        R (P.toInstrument.conditional ρ t ht)) :=
  ⟨P.toChannel_toInstrument, P.ensures_iff_forall_transcript ρ R⟩

/-- Compare the recorded local protocol with the program before either discards the
message. Include preparation of the Bell pair and removal of Alice's empty register. -/
theorem teleportationWithRecord :
    let M := teleportationLOCC.toInstrument.reindex teleportationTranscriptEquiv.symm
    let I := M.preprocess (.ofIsometry (attachTeleportationResource Qubit bellState))
    (I.postprocess fun _ => .ofIsometry (λ_ Qubit).hom).record (ZBasis 4) =
      teleportationProgram.recordedChannel :=
  teleportationLOCC_record_eq_program

/-- For states on a common system, the input spectrum is majorized by the target
spectrum precisely when a mixture of unitaries takes the target back to the input. -/
theorem spectralMixing (ρ σ : Density A) :
    (∀ k, largestKSum ρ.eigenvalue k ≤ largestKSum σ.eigenvalue k) ↔
      ∃ (ι : Type) (_ : Fintype ι) (p : Convexity.StdSimplex ℝ ι) (U : ι → unitary (Operator A)),
        (QuantumChannel.randomUnitaryOfDistribution p U).map σ = ρ := by
  have h : ρ.Majorize σ ↔ ∀ k, largestKSum ρ.eigenvalue k ≤ largestKSum σ.eigenvalue k := by
    rw [Density.Majorize, majorize_iff_forall_largestKSum, ρ.sum_eigenvalue,
      σ.sum_eigenvalue, and_iff_right rfl]
  rw [← h, Density.majorize_iff_exists_randomUnitary]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => eq_comm

/-- Quantify over actual protocol trees with arbitrary local dimensions at both ends.
Pad the two lists of squared Schmidt coefficients by zeros before comparing top sums. -/
theorem pureStateConversion (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ D)) :
    (∃ P : LOCCProtocol A B C D, P.Transforms (Density.pure ψ) (Density.pure φ)) ↔
      ∀ k, largestKSum (Sum.elim (fun i => ψ.schmidtCoefficient i ^ 2)
        (fun _ : φ.SchmidtIndex => 0)) k ≤
        largestKSum (Sum.elim (fun _ : ψ.SchmidtIndex => 0)
          (fun j => φ.schmidtCoefficient j ^ 2)) k :=
  ψ.loccConvertible_iff_largestKSum_schmidt φ

/-- For a pure target one can forget the transcript and check only the partial sums
strictly below the target Schmidt rank, even if the input rank is smaller. -/
theorem finiteSchmidtTest (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ D)) :
    (∃ P : LOCCProtocol A B C D, P.toChannel.map (Density.pure ψ) = Density.pure φ) ↔
      ∀ k < φ.schmidtRank, ψ.schmidtWeightSum k ≤ φ.schmidtWeightSum k := by
  rw [← ψ.loccConvertible_iff_forall_lt_schmidtRank φ]
  exact exists_congr fun P => (P.transforms_pure_iff_map_eq _ φ).symm

/-- A borrowed pair makes an impossible deterministic conversion possible. On every
positive-probability path the target and the returned pair are independent. -/
theorem entanglementCatalysis :
    let ψ := Catalysis.source
    let φ := Catalysis.target
    let c := Catalysis.catalyst
    (¬ ∃ P : LOCCProtocol (std 4) (std 4) (std 4) (std 4),
      P.Transforms (Density.pure ψ) (Density.pure φ)) ∧
      ∃ P : LOCCProtocol (std 4 ⊗ Qubit) (std 4 ⊗ Qubit) (std 4 ⊗ Qubit) (std 4 ⊗ Qubit),
        P.Transforms (Density.pure (ψ.bipartiteTensor c)) (Density.pure (φ.bipartiteTensor c)) :=
  ⟨Catalysis.not_loccConvertible, Catalysis.loccConvertible_bipartiteTensor⟩

end FQFP.Audit
