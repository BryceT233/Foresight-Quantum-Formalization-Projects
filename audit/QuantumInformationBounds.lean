/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Matrix.HermitianMajorization
import FQFP.CQM.Qudit.Channel.AmplitudeDampingMasterEquation
import FQFP.CQM.Qudit.Entropy.VonNeumann.ConditionalSubadditivity
import FQFP.CQM.Qudit.Entropy.VonNeumann.TypicalSubspace
import FQFP.CQM.Qudit.Entropy.VonNeumann.Unital
import FQFP.CQM.Qudit.ResourceTheory.LOCCEmbedding
import FQFP.CQM.Qudit.ResourceTheory.OneWay
import FQFP.QuantumProgram.Examples.TeleportationLOCC

/-! # Spectral, entropic and operational quantum information statements -/

open CategoryTheory MonoidalCategory DaggerCategory Qudit QuantumProgram Filter
open scoped Matrix

namespace FQFP.Audit

variable {A B C D : Qudit}

/-- Compare the complete spectrum, including its total, without a positivity hypothesis. -/
theorem hermitianMixing {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {X Y : Matrix n n 𝕜} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ((∑ i, hx.eigenvalues i) = ∑ i, hy.eigenvalues i) ∧
      (∀ k, largestKSum hx.eigenvalues k ≤ largestKSum hy.eigenvalues k) ↔
      ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix n n 𝕜),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ Matrix.unitaryGroup n 𝕜) ∧
          X = ∑ j, p j • (U j * Y * (U j)ᴴ) := by
  rw [← majorize_iff_forall_largestKSum]
  exact hx.majorize_iff_exists_sum_smul_unitary_conj hy

/-- Check the conditioning register of each summand for orders ACB, ABC and ACDB. -/
theorem conditionalSubadditivity (ρ : Density (A ⊗ (C ⊗ B))) (σ : Density (A ⊗ (B ⊗ C)))
    (τ : Density (A ⊗ (C ⊗ (D ⊗ B)))) :
    (ρ.vonNeumannEntropy - ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy ≤
      (ρ.map (α_ A C B).inv).partialTraceRight.conditionalEntropy +
        (ρ.partialTraceLeft.vonNeumannEntropy -
          ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy)) ∧
    (σ.conditionalEntropy ≤ (σ.map (α_ A B C).inv).partialTraceRight.conditionalEntropy +
      (((QuantumChannel.id A).tensor
        (QuantumChannel.partialTraceLeft B C)).map σ).conditionalEntropy) ∧
    (τ.vonNeumannEntropy -
      (τ.partialTraceLeft.map (α_ C D B).inv).partialTraceRight.vonNeumannEntropy ≤
        (τ.map (α_ A C (D ⊗ B)).inv).partialTraceRight.conditionalEntropy +
        (τ.partialTraceLeft.partialTraceLeft.vonNeumannEntropy -
          τ.partialTraceLeft.partialTraceLeft.partialTraceRight.vonNeumannEntropy)) :=
  ⟨ρ.conditionalEntropy_subadditive_first, σ.conditionalEntropy_subadditive_second,
    τ.conditionalEntropy_subadditive_joint⟩

/-- Condition all four terms of strong subadditivity on the same D. -/
theorem conditionalStrongSubadditivity (ρ : Density (A ⊗ ((B ⊗ D) ⊗ C))) :
    let BD := ρ.partialTraceLeft.partialTraceRight
    let d := BD.partialTraceLeft.vonNeumannEntropy
    (ρ.vonNeumannEntropy - d) + (BD.vonNeumannEntropy - d) ≤
      ((ρ.map (α_ A (B ⊗ D) C).inv).partialTraceRight.vonNeumannEntropy - d) +
        (ρ.partialTraceLeft.vonNeumannEntropy - d) :=
  ρ.conditionalEntropy_strongSubadditivity

/-- Extract an actual instrument and corrections from the unread channel criterion. -/
theorem singleMessageConversion (P : LOCCProtocol A B C B)
    (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ B))
    (h : P.toChannel.map (Density.pure ψ) = Density.pure φ) :
    ∃ (n : ℕ) (I : Instrument A C (Fin n)) (V : Fin n → (B ⟶ B)) (_ : ∀ i, IsUnitary (V i)),
      ∀ i (hi : 0 < (I.tensorRight (QuantumChannel.id B)).probability (Density.pure ψ) i),
        ((QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (V i))).map
          ((I.tensorRight (QuantumChannel.id B)).conditional (Density.pure ψ) i hi) =
          Density.pure φ :=
  ((P.transforms_pure_iff_map_eq _ _).mpr h).oneWay

/-- A resolved tree admits a normalized measurement with one operator per message.
The target is arbitrary and purity must be derived from the protocol. -/
theorem resolvedSingleMessage (P : LOCCProtocol A B C B)
    (ψ : UnitState (A ⊗ B)) (σ : Density (C ⊗ B)) (h : P.Transforms (Density.pure ψ) σ)
    (hr : P.IsResolved) :
    ∃ (n : ℕ) (f : Fin n → A.state →ₗ[ℂ] C.state)
      (hf : ∑ i, (f i).adjoint ∘ₗ f i = 1) (V : Fin n → (B ⟶ B)) (_ : ∀ i, IsUnitary (V i)),
      let I := (Instrument.ofOperators f hf).tensorRight (QuantumChannel.id B)
      ∀ i (hi : 0 < I.probability (Density.pure ψ) i),
        ((QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (V i))).map
          (I.conditional (Density.pure ψ) i hi) = σ :=
  h.exists_oneWay_of_resolved hr

/-- Allowing hidden Kraus alternatives on Bob's side invalidates the extension
to arbitrary mixed targets, even on a product of two pure qubits. -/
theorem localReplacementObstruction (a b : UnitState Qubit) :
    let τ := (Density.pure a).tensor (Density.maximallyMixed Qubit (by simp [Qubit]))
    (Density.pure (a.tensor b)).LOCCConvertible τ ∧
      ¬ (Density.pure (a.tensor b)).OneWayLOCC τ := by
  intro τ
  rw [← Density.tensor_pure]
  constructor
  · have h := ((Density.pure a).tensor (Density.pure b)).loccConvertible_tensor
      (QuantumChannel.id Qubit)
      (QuantumChannel.replacement Qubit (Density.maximallyMixed Qubit (by simp [Qubit])))
    rwa [QuantumChannel.map_tensor, QuantumChannel.map_id, QuantumChannel.map_replacement] at h
  · intro h
    have he := h.majorize.vonNeumannEntropy_le
    simp only [τ, Density.partialTraceLeft_tensor, Density.vonNeumannEntropy_pure,
      Density.vonNeumannEntropy_maximallyMixed] at he
    exact (Real.log_pos (by simp [Qubit])).not_ge he

/-- For each reported label Bob receives the sum over its fibre, normalized once. -/
theorem teleportationLabel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (I : Instrument (A ⊗ B) D ι) (g : ι → κ) (σ : Density (B ⊗ C)) (ρ : Density A) (i : κ)
    (hi : 0 < (teleportationInduced (I.coarseGrain g) σ).probability ρ i) :
    let J := teleportationInduced (I.coarseGrain g) σ
    (J.probability ρ i : ℂ) • (J.conditional ρ i hi).op =
      ∑ j ∈ Finset.univ.filter (fun j => g j = i), (teleportationInduced I σ).branch j ρ.op := by
  dsimp only
  rw [Instrument.probability_smul_conditional, teleportationInduced_coarseGrain,
    Instrument.branch_coarseGrain, LinearMap.sum_apply]

/-- A fixed recovery for one label separates all inputs capable of producing it. -/
theorem teleportationInjective {ι : Type*} [Fintype ι] (I : Instrument (A ⊗ B) D ι)
    (σ : Density (B ⊗ C)) (i : ι) :
    let J := teleportationInduced I σ
    (∃ R : QuantumChannel C A, ∀ ρ (h : 0 < J.probability ρ i),
      R.map (J.conditional ρ i h) = ρ) →
    ∀ ρ τ (hp : 0 < J.probability ρ i) (hq : 0 < J.probability τ i),
      J.conditional ρ i hp = J.conditional τ i hq → ρ = τ := by
  rintro J ⟨R, h⟩ ρ τ hp hq he
  exact TeleportationRecovers.injective I σ (R := R) (i := i) h hp hq he

/-- Bob keeps no measurement label after applying the standard Bell corrections. -/
theorem noisyBellTeleportation (σ : Density (Qubit ⊗ Qubit)) (ρ : Density Qubit) :
    σ.fidelity bellDensity ≤
      (((teleportationInduced localBellMeasurement σ).postprocess
        (fun i => QuantumChannel.ofIsometry (corrections i))).toChannel.map ρ).fidelity ρ :=
  teleportation_fidelity_of_resource σ ρ

/-- Check the sign, factor of two, initial condition and both off-diagonal entries. -/
theorem spontaneousEmission (r t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    let f := QuantumChannel.amplitudeDampingFlow r M
    f 0 = M ∧ HasDerivAt f
      !![(r : ℂ) * f t 1 1, -((r : ℂ) / 2) * f t 0 1;
         -((r : ℂ) / 2) * f t 1 0, -(r : ℂ) * f t 1 1] t := by
  refine ⟨QuantumChannel.amplitudeDampingFlow_zero _ _, ?_⟩
  simpa only [QuantumChannel.amplitudeDampingGenerator_eq] using
    QuantumChannel.hasDerivAt_amplitudeDampingFlow r M t

/-- Verify completeness and equality of the physical Kraus map with the ODE solution. -/
theorem spontaneousEmissionKraus (b : OrthonormalBasis (Fin 2) ℂ A.state)
    (X : Operator A) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    let K := QuantumChannel.amplitudeDampingKraus b (1 - Real.exp (-r * t))
    (∑ i, (K i).adjoint ∘ₗ K i) = 1 ∧
      LinearMap.toMatrixOrthonormal b (Superoperator.kraus K X) =
        QuantumChannel.amplitudeDampingFlow r (LinearMap.toMatrixOrthonormal b X) t :=
  ⟨QuantumChannel.amplitudeDampingKraus_normalized b _
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)))
    (sub_le_self _ (Real.exp_pos _).le), QuantumChannel.toMatrix_amplitudeDamping_eq_flow b X hr ht⟩

/-- One threshold works simultaneously for the typical space and every sub-rate test. -/
theorem typicalRankAndConverse (ρ : Density A) {R δ ε : ℝ}
    (hr : R < ρ.vonNeumannEntropy) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let σ := ρ.tensorCopies (n + 1)
      let P := σ.typicalProjection ((n + 1 : ℝ) * δ)
      (1 - ε ≤ σ.expectation P ∧
        (1 - ε) * Real.exp ((n + 1 : ℝ) * (ρ.vonNeumannEntropy - δ)) ≤
          (Module.finrank ℂ (LinearMap.range P) : ℝ) ∧
        (Module.finrank ℂ (LinearMap.range P) : ℝ) ≤
          Real.exp ((n + 1 : ℝ) * (ρ.vonNeumannEntropy + δ))) ∧
      ∀ Q : Operator (Qudit.tensorCopies A (n + 1)), IsStarProjection Q →
        (Module.finrank ℂ (LinearMap.range Q) : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) →
          σ.expectation Q < ε :=
  (ρ.eventually_typicalSubspace_bounds hd he).and (ρ.eventually_expectation_projection_lt hr he)

end FQFP.Audit
