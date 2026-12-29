/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.BitFlip
import FQFP.CQM.Qudit.Channel.Capacity.ProductStateCapacity
import FQFP.CQM.Qudit.Channel.Capacity.Recovery
import FQFP.CQM.Qudit.Channel.CloningError
import FQFP.CQM.Qudit.Channel.InformationDisturbance
import FQFP.CQM.Qudit.Channel.KrausRank
import FQFP.CQM.Qudit.Channel.Relaxation
import FQFP.CQM.Qudit.Error.AmplitudeDamping
import FQFP.CQM.Qudit.Error.AmplitudeDampingDistance
import FQFP.CQM.Qudit.Error.Depolarizing
import FQFP.CQM.Qudit.Error.SubspaceFidelity
import FQFP.CQM.Qudit.ErrorCorrection.DualRail
import FQFP.CQM.Qudit.Measurement.DistinguishableMixture
import FQFP.CQM.Qudit.Measurement.EnsembleDecoderBound
import FQFP.QuantumProgram.Circuit.CliffordT.BorrowedAncilla

/-! # Check operational coding rates, borrowed wires and noise channels -/

open Qudit Filter Topology

namespace FQFP.Audit

variable {H K : Qudit}

/-- The supremum over rates with vanishing worst-message error equals the supremum
of the entropy difference over single-use input ensembles. -/
theorem productInputCapacity (Φ : QuantumChannel H K) :
    sSup {R : ℝ | ∃ c : (n : ℕ) → ProductStateCode H K n (Fin ⌈Real.exp (n * R)⌉₊),
      Tendsto (fun n => ⨆ i, 1 - (c n).decode.probability
        ((Φ.tensorCopies n).map (Density.product ((c n).encode i))) (some i)) atTop (𝓝 0)} =
    sSup {s : ℝ | ∃ (α : Type) (_ : Fintype α) (e : Ensemble H α),
      (Φ.map e.mix).vonNeumannEntropy -
        ∑ a, e.weight a * (Φ.map (e.state a)).vonNeumannEntropy = s} := by
  simp_rw [← Ensemble.mix_map]
  exact Φ.productStateCapacity_eq_holevoChi

/-- At every nonnegative rate below the information of a particular ensemble the
requested integer message counts can be met without an asymptotic rate loss. -/
theorem reliableProductInputs (Φ : QuantumChannel H K) {α : Type} [Fintype α]
    (e : Ensemble H α) {R : ℝ} (hR : 0 ≤ R)
    (hlt : R < (Φ.map e.mix).vonNeumannEntropy -
      ∑ a, e.weight a * (Φ.map (e.state a)).vonNeumannEntropy) :
    ∃ c : (n : ℕ) → ProductStateCode H K n (Fin ⌈Real.exp (n * R)⌉₊),
      Tendsto (fun n => (c n).maxError Φ) atTop (𝓝 0) := by
  rw [← Ensemble.mix_map] at hlt
  exact Φ.achievesProductStateRate_of_lt_holevoChi hR
    (lt_of_lt_of_le hlt (Φ.le_holevoChi e))

open CategoryTheory MonoidalCategory QuantumProgram QuantumProgram.CliffordT

/-- The gate list changes only the target, adding the product of the three controls.
The borrowed wire can hold either bit, and every basis vector has amplitude one. -/
theorem borrowedGateAction (x : Fin 5 → Fin 2) :
    borrowedThreeControlledX.length = 4 ∧
    borrowedThreeControlledX.countP (Instruction.isGate .toffoli) = 4 ∧
    denote borrowedThreeControlledX (registerBasis (ZBasis 2) 5 x) =
      registerBasis (ZBasis 2) 5
        (Function.update x 3 (x 0 * (x 1 * x 2) + x 3)) := by
  obtain ⟨hl, hc⟩ := borrowedThreeControlledX_cost
  refine ⟨hl, hc, ?_⟩
  have he : denote borrowedThreeControlledX =
      orderedLift (fun _ => Qubit) Fin.castSuccEmb threeControlledX.toOperator :=
    borrowedThreeControlledX_correct
  rw [he, threeControlledX_basis]
  rfl

/-- Even if the caller holds an entangled reference, the implementation agrees with
acting on only the four data wires and leaving the fifth untouched. -/
theorem borrowedGateWithReference (v : (qubitMemory 5 ⊗ H).state) :
    Operator.tensor (denote borrowedThreeControlledX) (1 : Operator H) v =
      Operator.tensor (orderedLift (fun _ => Qubit) Fin.castSuccEmb threeControlledX.toOperator)
        (1 : Operator H) v :=
  borrowedThreeControlledX_correct.withReference v

/-- A common finite unitary ensemble realizes the linear depolarizing map, including
its action on entangled inputs. The same channel contracts trace distance exactly
and cannot increase any natural trace power. -/
theorem depolarizingNoise (hd : Module.finrank ℂ H.state ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ Φ : QuantumChannel H H, Φ.IsRandomUnitary ∧
      (∀ A : Operator H, Φ.toSuperoperator A =
        ((1 - p : ℝ) : ℂ) • A + (p * A.trace / (Module.finrank ℂ H.state : ℂ)) • 1) ∧
      (∀ (R : Qudit) (ρ : Density (H ⊗ R)), (Φ.tensor (QuantumChannel.id R)).map ρ =
        Density.mix p hp₀ hp₁ ((Density.maximallyMixed H hd).tensor ρ.partialTraceLeft) ρ) ∧
      (∀ ρ σ, (Φ.map ρ).traceDistance (Φ.map σ) = (1 - p) * ρ.traceDistance σ) ∧
      ∀ (ρ : Density H) (k : ℕ), ((Φ.map ρ).op ^ k).trace.re ≤ (ρ.op ^ k).trace.re := by
  refine ⟨QuantumChannel.depolarizing H hd p hp₀ hp₁,
    QuantumChannel.isRandomUnitary_depolarizing hd p hp₀ hp₁, ?_,
    fun _ => QuantumChannel.map_depolarizing_tensor_id hd p hp₀ hp₁,
    QuantumChannel.traceDistance_depolarizing hd p hp₀ hp₁,
    QuantumChannel.trace_pow_depolarizing_le hd p hp₀ hp₁⟩
  intro A
  rw [QuantumChannel.depolarizing_apply, Density.op_maximallyMixed, smul_smul, smul_smul,
    ← div_eq_mul_inv, add_comm]

/-- A single channel has the prescribed action on every operator and the two
degradation thresholds, including their common endpoint. -/
theorem amplitudeDampingOrder (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    ∃ Φ : QuantumChannel H H,
      (∀ A : Operator H, let M := LinearMap.toMatrixOrthonormal b A
        LinearMap.toMatrixOrthonormal b (Φ.toSuperoperator A) =
          !![M 0 0 + γ * M 1 1, Real.sqrt (1 - γ) * M 0 1;
             Real.sqrt (1 - γ) * M 1 0, (1 - (γ : ℂ)) * M 1 1]) ∧
      (Φ.IsUnital ↔ γ = 0) ∧ (Φ.IsDegradable ↔ γ ≤ 1 / 2) ∧
      (Φ.IsAntidegradable ↔ 1 / 2 ≤ γ) :=
  ⟨QuantumChannel.amplitudeDamping b γ h₀ h₁,
    QuantumChannel.toMatrix_amplitudeDamping b γ h₀ h₁,
    QuantumChannel.isUnital_amplitudeDamping_iff b γ h₀ h₁,
    QuantumChannel.isDegradable_amplitudeDamping_iff b γ h₀ h₁,
    QuantumChannel.isAntidegradable_amplitudeDamping_iff b γ h₀ h₁⟩

/-- The excited input attains the root fidelity minimum over pure inputs. Allowing
arbitrary joint density inputs with an untouched reference gives the same minimum. -/
theorem amplitudeDampingMinimum (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let Φ := QuantumChannel.amplitudeDamping b γ h₀ h₁
    IsLeast (Set.range fun v : UnitState H =>
      (Density.pure v).fidelity (Φ.map (Density.pure v))) (Real.sqrt (1 - γ)) ∧
    ∀ R : Qudit, Module.finrank ℂ R.state ≠ 0 →
      IsLeast (Set.range fun ρ => ((Φ.tensor (QuantumChannel.id R)).map ρ).fidelity ρ)
        (Real.sqrt (1 - γ)) := by
  refine ⟨⟨⟨UnitState.ofBasis b 1, ?_⟩, ?_⟩,
    fun _ => QuantumChannel.isLeast_fidelity_amplitudeDamping_tensor_id b γ h₀ h₁⟩
  · exact (Density.fidelity_comm ..).trans
      (QuantumChannel.fidelity_amplitudeDamping_excited b γ h₀ h₁)
  · rintro _ ⟨v, rfl⟩
    exact (QuantumChannel.le_fidelity_amplitudeDamping b γ h₀ h₁ _).trans_eq
      (Density.fidelity_comm ..)

open Qudit.QuantumChannel
open scoped TensorProduct

/-- Exercise 8.23 with the two loss amplitudes summed inside one Kraus operator.
Both operators are restricted to logical inputs before comparing the channels. -/
def dualRailOriginal : Prop :=
  ∀ (H : Qudit) (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
    let Φ := amplitudeDamping b γ h₀ h₁
    let V := dualRail b
    let w : (H ⊗ H).state := b 0 ⊗ₜ[ℂ] b 0
    let L := fun i => (Real.sqrt γ : ℂ) • (ket w ∘ₗ bra (b i))
    Superoperator.kraus ![(Real.sqrt (1 - γ) : ℂ) • V.hom, L 0 + L 1] =
      ((Φ.tensor Φ).comp (ofIsometry V)).toSuperoperator

/-- At complete loss the proposed sum already fails trace preservation. -/
theorem refutesDualRailOriginal : ¬ dualRailOriginal := by
  intro h
  have ht := (dualRailDamping (ZBasis 2) 1 zero_le_one le_rfl).tracePreserving
  rw [← show _ = (dualRailDamping (ZBasis 2) 1 zero_le_one le_rfl).toSuperoperator from
    h Qubit (ZBasis 2) 1 zero_le_one le_rfl] at ht
  exact not_tracePreserving_combined_dualRailLoss (ZBasis 2) 1 zero_lt_one ht

/-- Check the codewords, the joint output, and both outcomes of a vacuum test.
The accepted branch is unnormalized, including when its probability vanishes. -/
def dualRailCorrected : Prop :=
  ∀ (H : Qudit) (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
    let Φ := amplitudeDamping b γ h₀ h₁
    let V := dualRail b
    let E := ofIsometry V
    let N := (Φ.tensor Φ).comp E
    let vacuum := Density.pure ((UnitState.ofBasis b 0).tensor (UnitState.ofBasis b 0))
    V.hom (b 0) = b 0 ⊗ₜ[ℂ] b 1 ∧ V.hom (b 1) = b 1 ⊗ₜ[ℂ] b 0 ∧
    (∀ (R : Qudit) (ρ : Density (H ⊗ R)),
      (N.tensor (.id R)).map ρ = Density.mix γ h₀ h₁ (vacuum.tensor ρ.partialTraceLeft)
        ((E.tensor (.id R)).map ρ)) ∧
    (dualRailDetector b).branch 0 ∘ₗ N.toSuperoperator =
      (γ : ℂ) • (replacement H vacuum).toSuperoperator ∧
    (dualRailDetector b).branch 1 ∘ₗ N.toSuperoperator =
      ((1 - γ : ℝ) : ℂ) • E.toSuperoperator ∧
    (0 < γ → ∀ D : QuantumChannel (H ⊗ H) (H ⊗ H), D.comp N ≠ E)

/-- Independent damping gives detectable loss, with no deterministic exact recovery
at positive loss probability. -/
theorem provesDualRailCorrected : dualRailCorrected :=
  fun _ b γ h₀ h₁ => ⟨dualRail_basis b 0, dualRail_basis b 1,
    fun _ ρ => map_dualRailDamping_tensor_id b γ h₀ h₁ ρ,
    dualRailDetector_branch b γ h₀ h₁ 0, dualRailDetector_branch b γ h₀ h₁ 1,
    not_corrects_dualRail b γ h₀ h₁⟩

open scoped Matrix NNReal

/-- Check the diagonal and random phase-flip families, their unitary mixing and
the action on an arbitrary operator in the specified basis. -/
theorem phaseDampingRepresentations (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let q := (1 - Real.sqrt (1 - p)) / 2
    let P := fun i => Operator.outer (b i) (b i)
    let E := ![P 0 + (Real.sqrt (1 - p) : ℂ) • P 1, (Real.sqrt p : ℂ) • P 1]
    let F := ![(Real.sqrt (1 - q) : ℂ) • (1 : Operator H), (Real.sqrt q : ℂ) • (P 0 - P 1)]
    let Φ := phaseDamping b p hp₀ hp₁
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ ∀ i, E i = ∑ j, U i j • F j) ∧
    Φ.toSuperoperator = Superoperator.kraus E ∧
    Φ.toSuperoperator = Superoperator.kraus F ∧ Φ.IsUnital ∧
    ∀ A : Operator H, let M := LinearMap.toMatrixOrthonormal b A
      LinearMap.toMatrixOrthonormal b (Φ.toSuperoperator A) =
        !![M 0 0, Real.sqrt (1 - p) * M 0 1; Real.sqrt (1 - p) * M 1 0, M 1 1] := by
  intro q P E F Φ
  obtain ⟨h₀, h₁⟩ := phaseDamping_flipProb_mem p hp₀
  have hu := Matrix.mem_unitaryGroup_iff'.mp (phaseDampingMixing_unitary h₀ h₁)
  have he (i : Fin 2) : E i = ∑ j, phaseDampingMixing q i j • F j := by
    refine (phaseDampingKraus_eq_mix b p hp₀ hp₁ i).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j
    · rfl
    · exact congrArg (fun T => phaseDampingMixing q i 1 • ((Real.sqrt q : ℂ) • T))
        (phaseFlipZ_val b)
  exact ⟨⟨_, hu, he⟩, rfl, Superoperator.kraus_eq_of_isometry _ hu he,
    (isRandomUnitary_phaseDamping b p hp₀ hp₁).isUnital, toMatrix_phaseDamping b p hp₀ hp₁⟩

/-- Exercise 8.30 read in rates per unit time, with finite logarithms. -/
def relaxationOriginal : Prop :=
  ∀ γ p : ℝ, 0 ≤ γ → γ < 1 → 0 ≤ p → p < 1 →
    -Real.log (Real.sqrt (1 - γ) * Real.sqrt (1 - p)) ≤ -Real.log (1 - γ) / 2

/-- Even equal nonzero probabilities of energy loss and scattering violate the bound. -/
theorem refutesRelaxationOriginal : ¬ relaxationOriginal := by
  intro h
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hl : (1 / 2 : ℝ) < 1 := by norm_num
  exact (half_longitudinalRate_lt _ _ hl hp hl).not_ge (h _ _ hp.le hl hp.le hl)

/-- Separate rates from their reciprocal times, so the latter only occur for
nonzero longitudinal rate. -/
def relaxationCorrected : Prop :=
  ∀ γ p : ℝ, 0 ≤ γ → γ < 1 → 0 ≤ p → p < 1 →
    let r := -Real.log (1 - γ)
    let d := -Real.log (Real.sqrt (1 - p))
    let c := -Real.log (Real.sqrt (1 - γ) * Real.sqrt (1 - p))
    c = r / 2 + d ∧ r / 2 ≤ c ∧ (0 < p → r / 2 < c) ∧ (0 < γ → 1 / c ≤ 2 * (1 / r))

/-- The extra phase loss increases the rate and shortens the coherence time. -/
theorem provesRelaxationCorrected : relaxationCorrected :=
  fun γ p _ hg h₀ hp => ⟨transverseRate_eq γ p hg hp, half_longitudinalRate_le γ p h₀ hg hp,
    fun h => half_longitudinalRate_lt γ p hg h hp, fun h => transverseTime_le γ p h₀ h hg hp⟩

/-- Independently check the two exponential factors and the time composition law. -/
theorem relaxationDynamics (b : OrthonormalBasis (Fin 2) ℂ H.state) (r d : ℝ≥0) :
    ∃ Φ : ℝ≥0 → QuantumChannel H H, Φ 0 = .id H ∧
      (∀ s t, Φ (s + t) = (Φ t).comp (Φ s)) ∧
      ∀ (t : ℝ≥0) (A : Operator H),
        let M := LinearMap.toMatrixOrthonormal b A
        let u : ℂ := Real.exp (-(r : ℝ) * t)
        let v : ℂ := Real.exp (-((r : ℝ) / 2 + d) * t)
        LinearMap.toMatrixOrthonormal b ((Φ t).toSuperoperator A) =
          !![M 0 0 + (1 - u) * M 1 1, v * M 0 1; v * M 1 0, u * M 1 1] :=
  ⟨relaxation b r d, relaxation_zero b r d, relaxation_add b r d, toMatrix_relaxation b r d⟩

/-- Agreement on every input operator is exactly isometric mixing of the shorter family. -/
theorem krausFreedom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (E : ι → H.state →ₗ[ℂ] K.state) (F : κ → H.state →ₗ[ℂ] K.state)
    (hd : Fintype.card ι ≤ Fintype.card κ) :
    (∀ A : Operator H, ∑ i, F i ∘ₗ A ∘ₗ (F i).adjoint = ∑ j, E j ∘ₗ A ∘ₗ (E j).adjoint) ↔
      ∃ U : Matrix κ ι ℂ, Uᴴ * U = 1 ∧ ∀ i, F i = ∑ j, U i j • E j := by
  rw [← Superoperator.kraus_eq_iff_exists_isometry E F hd, LinearMap.ext_iff]
  simp only [Superoperator.kraus_apply]

/-- In any input basis, the Choi rank is the least possible number of summands,
and a linearly independent decomposition attains it. -/
theorem leastKrausCount {δ : Type*} [Fintype δ] (b : OrthonormalBasis δ ℂ H.state)
    (Φ : Superoperator H K) (hΦ : Φ.IsCompletelyPositive) :
    let r := Module.finrank ℂ (LinearMap.range (Superoperator.choi b Φ))
    IsLeast {n : ℕ | ∃ E : Fin n → H.state →ₗ[ℂ] K.state,
      ∀ A, Φ A = ∑ i, E i ∘ₗ A ∘ₗ (E i).adjoint} r ∧
    ∃ E : Fin r → H.state →ₗ[ℂ] K.state, LinearIndependent ℂ E ∧ Φ = Superoperator.kraus E := by
  rw [hΦ.finrank_range_choi b]
  obtain ⟨E, hE, hi⟩ := hΦ.exists_minimal_kraus
  refine ⟨⟨⟨E, fun A => ?_⟩, ?_⟩, E, hi, hE⟩
  · exact (LinearMap.congr_fun hE A).trans (Superoperator.kraus_apply E A)
  rintro n ⟨F, hF⟩
  have he : Φ = Superoperator.kraus F := LinearMap.ext fun A =>
    (hF A).trans (Superoperator.kraus_apply F A).symm
  simpa only [Fintype.card_fin] using (hΦ.exists_kraus_iff (Fin n)).mp ⟨F, he⟩

/-- The smallest dimension of a discarded environment equals the Choi rank. -/
theorem leastEnvironmentDimension {δ : Type*} [Fintype δ] (b : OrthonormalBasis δ ℂ H.state)
    (Φ : QuantumChannel H K) :
    IsLeast {n : ℕ | Nonempty (Φ.Dilation (std n))}
      (Module.finrank ℂ (LinearMap.range (Superoperator.choi b Φ.toSuperoperator))) := by
  rw [Φ.completelyPositive.finrank_range_choi b]
  refine ⟨⟨Φ.minimalDilation⟩, ?_⟩
  intro n hn
  simpa only [finrank_std] using (Φ.nonempty_dilation_iff (std n)).mp hn

/-- Compute the fidelity from any Kraus family and the exchange from any
environment. Both the textbook and input-rank bounds hold in nats. -/
theorem quantumFano {ι : Type*} [Fintype ι] {E : Qudit} (Φ : QuantumChannel H H)
    (ρ : Density H) (d : Φ.Dilation E) (A : ι → Operator H)
    (hA : Φ.toSuperoperator = Superoperator.kraus A) :
    let F := ∑ i, ‖ρ.expectationComplex (A i)‖ ^ 2
    let n : ℝ := Module.finrank ℂ H.state
    let r : ℝ := Module.finrank ℂ (LinearMap.range ρ.op)
    (d.complementary.map ρ).vonNeumannEntropy ≤
      Real.binEntropy F + (1 - F) * Real.log (n ^ 2 - 1) ∧
    (d.complementary.map ρ).vonNeumannEntropy ≤
      Real.binEntropy F + (1 - F) * Real.log (n * r - 1) := by
  rw [← ρ.entanglementFidelity_eq_sum Φ A hA, ← d.entropyExchange_eq]
  exact ⟨Φ.entropyExchange_le_binEntropy_add ρ, Φ.entropyExchange_le_binEntropy_add_of_rank ρ⟩

/-- Compare the three environment outputs without requiring compatible dilations. -/
theorem exchangeTriangle {L E G J : Qudit} (Φ : QuantumChannel H K) (Ψ : QuantumChannel K L)
    (ρ : Density H) (d : Φ.Dilation E) (e : Ψ.Dilation G) (f : (Ψ.comp Φ).Dilation J) :
    let x := (d.complementary.map ρ).vonNeumannEntropy
    let y := (e.complementary.map (Φ.map ρ)).vonNeumannEntropy
    let z := (f.complementary.map ρ).vonNeumannEntropy
    x ≤ y + z ∧ y ≤ z + x ∧ z ≤ x + y := by
  rw [← d.entropyExchange_eq, ← e.entropyExchange_eq, ← f.entropyExchange_eq]
  obtain ⟨h, h'⟩ := Φ.entropyExchange_triangle Ψ ρ
  rw [abs_le] at h
  exact ⟨by linarith only [h.2], by linarith only [h.1], h'⟩

/-- A test on a purification yields a lower bound on both coherent information
and the achievable rate, with the conversion to qubits made explicit. -/
theorem recoveryRate {R : Qudit} (Φ : QuantumChannel H K) (D : QuantumChannel K H)
    (ρ : Density H) (ψ : UnitState (H ⊗ R)) (hψ : (Density.pure ψ).partialTraceRight = ρ) :
    let τ := Density.pure ψ
    let F := ((((D.comp Φ).tensor (.id R)).map τ).fidelity τ) ^ 2
    let m : ℝ := Module.finrank ℂ H.state * Module.finrank ℂ (LinearMap.range ρ.op)
    let B := ρ.vonNeumannEntropy - 2 * (Real.binEntropy F + (1 - F) * Real.log (m - 1))
    B ≤ Φ.coherentInfo ρ ∧ B ≤ Φ.quantumCapacity * Real.log 2 := by
  dsimp only
  rw [← ρ.entanglementFidelity_eq_of_purification (D.comp Φ) ψ hψ]
  exact ⟨sub_le_comm.mp (Φ.sub_coherentInfo_le_of_recovery D ρ),
    (div_le_iff₀ (by positivity : 0 < Real.log 2)).mp
      (Φ.le_quantumCapacity_of_recovery_fidelity D ρ)⟩

/-- If the joint input and reference are restored, the noise adds exactly the
entropy exchanged in recovery, and coherent information attains the input entropy. -/
theorem perfectRecoveryEntropy (Φ : QuantumChannel H K) (D : QuantumChannel K H) (ρ : Density H)
    (h : ((D.comp Φ).tensor (.id H)).map (Density.pure ρ.purify) = Density.pure ρ.purify) :
    (Φ.map ρ).vonNeumannEntropy = ρ.vonNeumannEntropy + D.entropyExchange (Φ.map ρ) ∧
    Φ.coherentInfo ρ = ρ.vonNeumannEntropy := by
  have hf : ρ.entanglementFidelity (D.comp Φ) = 1 := by
    simp only [Density.entanglementFidelity, h, Density.fidelity_self, one_pow]
  exact ⟨by linarith only [Φ.entropy_balance_of_entanglementFidelity_eq_one D ρ hf],
    Φ.coherentInfo_eq_of_entanglementFidelity_eq_one D ρ hf⟩

/-- On a nonzero system a channel fixes some state. If it decreases every nonzero
trace distance, this state is unique. -/
theorem channelFixedPoints [Nonempty (Density H)] (Φ : QuantumChannel H H) :
    (∃ ρ, Φ.map ρ = ρ) ∧
      ((∀ ρ σ, ρ ≠ σ → (Φ.map ρ).traceDistance (Φ.map σ) < ρ.traceDistance σ) →
        ∃! ρ, Φ.map ρ = ρ) :=
  ⟨Φ.exists_fixedPoint, fun h => QuantumChannel.StrictlyContractive.existsUnique_fixedPoint
    (Φ := Φ) (fun ρ σ => h ρ σ)⟩

/-- Commutation on density states suffices for simultaneous stationarity. -/
theorem commonStationaryState [Nonempty (Density H)] {ι : Type*} (Φ : ι → QuantumChannel H H)
    (h : ∀ i j ρ, (Φ i).map ((Φ j).map ρ) = (Φ j).map ((Φ i).map ρ)) :
    ∃ ρ, ∀ i, (Φ i).map ρ = ρ :=
  QuantumChannel.exists_common_fixedPoint Φ h

/-- A single channel realizes the prescribed mixture on every input. Its exact distance
formula includes zero steps and both endpoint probabilities. -/
theorem replacementDynamics (Φ : QuantumChannel H H) (τ : Density H)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ Ψ : QuantumChannel H H, (∀ ρ, Ψ.map ρ = Density.mix p hp₀ hp₁ τ (Φ.map ρ)) ∧
      (∀ ρ σ n, (Ψ.map^[n] ρ).traceDistance (Ψ.map^[n] σ) =
        (1 - p) ^ n * (Φ.map^[n] ρ).traceDistance (Φ.map^[n] σ)) ∧
      (0 < p → (∀ ρ σ, ρ ≠ σ → (Ψ.map ρ).traceDistance (Ψ.map σ) < ρ.traceDistance σ) ∧
        (∃! σ, Ψ.map σ = σ) ∧
        ∀ σ, Ψ.map σ = σ → ∀ ρ, Tendsto (fun n => Ψ.map^[n] ρ) atTop (𝓝 σ)) := by
  refine ⟨QuantumChannel.mix p hp₀ hp₁ (.replacement H τ) Φ, ?_,
    QuantumChannel.traceDistance_iterate_mix_replacement p hp₀ hp₁ τ Φ, fun hp => ⟨?_, ?_, ?_⟩⟩
  · intro ρ
    rw [QuantumChannel.mix_map, QuantumChannel.map_replacement]
  · intro ρ σ hne
    exact QuantumChannel.strictlyContractive_mix_replacement p hp₀ hp₁ τ Φ hp hne
  · exact QuantumChannel.existsUnique_fixedPoint_mix_replacement p hp₀ hp₁ τ Φ hp
  · exact fun _ => QuantumChannel.tendsto_iterate_mix_replacement p hp₀ hp₁ τ Φ hp

open QuantumChannel in
/-- The parameter is the probability of applying X. The state action fixes the
probability convention independently of the stationary-state test. -/
theorem bitFlipStationary (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let Φ := bitFlip p hp₀ hp₁
    (∀ ρ, Φ.map ρ = Density.mix p hp₀ hp₁ (ρ.map Qubit.pauliX.asHom) ρ) ∧
    (∀ ρ σ, (Φ.map ρ).traceDistance (Φ.map σ) ≤ ρ.traceDistance σ) ∧
    (¬ ∀ ρ σ, ρ ≠ σ → (Φ.map ρ).traceDistance (Φ.map σ) < ρ.traceDistance σ) ∧
    (∀ ρ, Φ.map ρ = ρ ↔ p = 0 ∨ (ρ.toMatrix Qubit.xBasis).IsDiag) := by
  refine ⟨?_, (bitFlip p hp₀ hp₁).traceDistance_map_le, ?_, map_bitFlip_eq_self_iff p hp₀ hp₁⟩
  · intro ρ
    rw [bitFlip, mix_map, map_ofIsometry, QuantumChannel.map_id]
  · exact fun h => not_strictlyContractive_bitFlip p hp₀ hp₁ (fun ρ σ => h ρ σ)

open QuantumChannel in
/-- The alternative channel uses the unread Lüders instrument of the two X eigenspaces. -/
theorem bitFlipByUnreadMeasurement (p : ℝ) (hp₀ : 0 ≤ p) (hp : p ≤ 1 / 2) :
    (∀ i, Qubit.pauliX.asHom.hom (Qubit.xBasis i) =
      if i = 0 then Qubit.xBasis i else -Qubit.xBasis i) ∧
    bitFlip p hp₀ (by linarith) = mix (2 * p) (by positivity) (by linarith)
      (POVM.ofBasis Qubit.xBasis).luders.toChannel (.id Qubit) := by
  refine ⟨Qubit.pauliX_xBasis, ?_⟩
  rw [bitFlip_eq_mix_dephase _ _ _ hp, dephase_eq_luders]

open QuantumChannel in
/-- Distances to the X measurement output decay geometrically in the interior.
At the deterministic flip endpoint two steps restore the input. -/
theorem bitFlipDynamics (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ρ : Density Qubit) :
    let Φ := bitFlip p hp₀ hp₁
    let σ := (POVM.ofBasis Qubit.xBasis).luders.toChannel.map ρ
    (∀ n, (Φ.map^[n] ρ).traceDistance σ = |1 - 2 * p| ^ n * ρ.traceDistance σ) ∧
    (0 < p → p < 1 → Tendsto (fun n => Φ.map^[n] ρ) atTop (𝓝 σ)) ∧
    (p = 1 → Φ.map (Φ.map ρ) = ρ) := by
  rw [bitFlip_eq_phaseFlip, ← dephase_eq_luders]
  refine ⟨traceDistance_iterate_phaseFlip_dephase _ _ _ _ ρ,
    fun h₀ h₁ => tendsto_iterate_phaseFlip _ _ _ _ h₀ h₁ ρ, ?_⟩
  rintro rfl
  exact involutive_phaseFlip_one _ ρ

/-- Purity is bounded by one and detects exactly the densities of unit vectors. -/
theorem purityCriterion (ρ : Density H) :
    ρ.purity ≤ 1 ∧ (ρ.purity = 1 ↔ ∃ v : UnitState H, ρ = Density.pure v) :=
  ⟨ρ.purity_le_one, ρ.purity_eq_one_iff_isPure⟩

/-- All densities have unique coordinates, with the expected radius and distance laws. -/
theorem blochGeometry (ρ σ : Density Qubit) :
    (∃! r : BlochBall, r.density = ρ) ∧
    ρ.purity = (1 + ‖ρ.blochVector.val‖ ^ 2) / 2 ∧
    (ρ.IsPure ↔ ‖ρ.blochVector.val‖ = 1) ∧
    2 * ρ.traceDistance σ = ‖ρ.blochVector.val - σ.blochVector.val‖ := by
  refine ⟨⟨ρ.blochVector, ρ.density_blochVector, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr
    rw [← hr, BlochBall.blochVector_density]
  · simpa only [Density.density_blochVector] using ρ.blochVector.purity_density
  · simpa only [Density.density_blochVector] using ρ.blochVector.isPure_density_iff
  · rw [Density.traceDistance_eq_bloch]
    ring

open QuantumChannel in
/-- No smaller uniform constant works, and every positive damping rate selects the ground state. -/
theorem dampingContraction (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let Φ := amplitudeDamping (ZBasis 2) γ h₀ h₁
    IsLeast {c : ℝ | ∀ ρ σ : Density Qubit,
      (Φ.map ρ).traceDistance (Φ.map σ) ≤ c * ρ.traceDistance σ} (Real.sqrt (1 - γ)) ∧
    (0 < γ → (∀ ρ σ : Density Qubit, ρ ≠ σ →
      (Φ.map ρ).traceDistance (Φ.map σ) < ρ.traceDistance σ) ∧
      ∀ ρ, Tendsto (fun n => Φ.map^[n] ρ) atTop
        (𝓝 (Density.pure (UnitState.ofBasis (ZBasis 2) 0)))) := by
  refine ⟨⟨traceDistance_amplitudeDamping_le γ h₀ h₁, ?_⟩, fun hγ =>
    ⟨fun _ _ hne => strictlyContractive_amplitudeDamping γ h₀ h₁ hγ hne,
      tendsto_iterate_amplitudeDamping γ h₀ h₁ hγ⟩⟩
  intro c hc
  obtain ⟨ρ, σ, hd, he⟩ := exists_traceDistance_amplitudeDamping_eq γ h₀ h₁
  simpa only [hd, he, mul_one] using hc ρ σ

/-- Root fidelity defines a bounded angle metric and channels do not expand it. -/
theorem fidelityAngle (Φ : QuantumChannel H K) (ρ σ τ : Density H) :
    let a := fun x y : Density H => Real.arccos (x.fidelity y)
    0 ≤ a ρ σ ∧ a ρ σ ≤ Real.pi / 2 ∧ (a ρ σ = 0 ↔ ρ = σ) ∧
    a ρ σ = a σ ρ ∧ a ρ τ ≤ a ρ σ + a σ τ ∧
    Real.arccos ((Φ.map ρ).fidelity (Φ.map σ)) ≤ a ρ σ ∧
    ρ.traceDistance σ ≤ Real.sin (a ρ σ) ∧
    a ρ σ ≤ Real.arccos (1 - ρ.traceDistance σ) :=
  ⟨ρ.buresAngle_nonneg σ, ρ.buresAngle_le_pi_div_two σ, ρ.buresAngle_eq_zero_iff σ,
    ρ.buresAngle_comm σ, ρ.buresAngle_triangle σ τ, Φ.buresAngle_map_le ρ σ,
    ρ.traceDistance_le_sin_buresAngle σ, ρ.buresAngle_le_arccos_one_sub_traceDistance σ⟩

/-- The angular supremum is attained, gives the optimal fidelity budget and composes. -/
theorem angleChaining {L : Qudit} [Nonempty (Density H)] (Φ Ψ : QuantumChannel H K)
    (Φ' Ψ' : QuantumChannel K L) (ε : ℝ) :
    IsGreatest (Set.range fun ρ => Real.arccos ((Φ.map ρ).fidelity (Ψ.map ρ))) (Φ.angleError Ψ) ∧
    ((∀ ρ, 1 - ε ≤ (Φ.map ρ).fidelity (Ψ.map ρ)) ↔ 1 - Real.cos (Φ.angleError Ψ) ≤ ε) ∧
    (⨆ ρ, Real.arccos ((Φ'.map (Φ.map ρ)).fidelity (Ψ'.map (Ψ.map ρ)))) ≤
      Φ.angleError Ψ + Φ'.angleError Ψ' := by
  refine ⟨Φ.isGreatest_angleError Ψ, Φ.approximates_iff_one_sub_cos_angleError_le Ψ ε, ?_⟩
  simpa only [QuantumChannel.angleError, QuantumChannel.map_comp, Density.buresAngle] using
    Φ.angleError_comp_le Ψ Φ' Ψ'

open QuantumChannel in
/-- Uniform per-step fidelity guarantees imply a fidelity guarantee on the final outputs. -/
theorem composeFidelity {L : Qudit} (Φ Ψ : QuantumChannel H K) (Φ' Ψ' : QuantumChannel K L)
    (ε δ : ℝ) (h : ∀ ρ, 1 - ε ≤ (Φ.map ρ).fidelity (Ψ.map ρ))
    (h' : ∀ σ, 1 - δ ≤ (Φ'.map σ).fidelity (Ψ'.map σ)) (ρ : Density H) :
    Real.cos (min (Real.pi / 2) (Real.arccos (1 - ε) + Real.arccos (1 - δ))) ≤
      (Φ'.map (Φ.map ρ)).fidelity (Ψ'.map (Ψ.map ρ)) := by
  have ha : Φ.Approximates Ψ ε := h
  have hb : Φ'.Approximates Ψ' δ := h'
  simpa only [sub_sub_cancel, map_comp] using hb.comp ha ρ

open QuantumChannel in
/-- The initial discrepancy counts even when no steps are taken. -/
theorem angularTrajectory {S : ℕ → Qudit} (Φ Ψ : ∀ i, QuantumChannel (S i) (S (i + 1)))
    (ρ σ : Density (S 0)) (n : ℕ) :
    let bound := Real.arccos (ρ.fidelity σ) + ∑ i ∈ Finset.range n, (Φ i).angleError (Ψ i)
    Real.arccos ((trajectory Φ ρ n).fidelity (trajectory Ψ σ n)) ≤ bound ∧
    (trajectory Φ ρ n).traceDistance (trajectory Ψ σ n) ≤ Real.sin (min (Real.pi / 2) bound) :=
  ⟨buresAngle_trajectory_le Φ Ψ ρ σ n, traceDistance_trajectory_le_sin Φ Ψ ρ σ n⟩

open QuantumChannel in
/-- An untouched reference of any positive dimension leaves the damping angle unchanged. -/
theorem dampingAngle (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let Φ := amplitudeDamping b γ h₀ h₁
    Φ.angleError (QuantumChannel.id H) = Real.arccos (Real.sqrt (1 - γ)) ∧
    ∀ R : Qudit, Module.finrank ℂ R.state ≠ 0 →
      (Φ.tensor (QuantumChannel.id R)).angleError (QuantumChannel.id (H ⊗ R)) =
        Φ.angleError (QuantumChannel.id H) := by
  refine ⟨angleError_amplitudeDamping b γ h₀ h₁, fun R hR => ?_⟩
  exact (angleError_amplitudeDamping_tensor_id b γ h₀ h₁ hR).trans
    (angleError_amplitudeDamping b γ h₀ h₁).symm

/-- Mixture preservation alone forces a nonzero cloning error even with a fixed blank. -/
theorem affineCloning (f : Density (H ⊗ K) → Density (H ⊗ H))
    (hf : ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : Density (H ⊗ K)),
      f (Density.mix p hp hp' x y) = Density.mix p hp hp' (f x) (f y))
    (ρ σ : Density H) (τ : Density K) (hne : ρ ≠ σ)
    (hρ : f (ρ.tensor τ) = ρ.tensor ρ) (hσ : f (σ.tensor τ) = σ.tensor σ)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let μ := Density.mix p hp.le hp'.le ρ σ
    f (μ.tensor τ) ≠ μ.tensor μ ∧
      (f (μ.tensor τ)).traceDistance (μ.tensor μ) = 2 * p * (1 - p) * ρ.traceDistance σ ^ 2 := by
  have he := Density.traceDistance_cloning_mix_of_map_mix (fun x => f (x.tensor τ)) hρ hσ
    p hp.le hp'.le (by rw [Density.mix_tensor, hf])
  refine ⟨?_, he⟩
  intro hc
  have hd : 0 < ρ.traceDistance σ := dist_pos.mpr hne
  have hpos : 0 < 2 * p * (1 - p) * ρ.traceDistance σ ^ 2 := by
    have := sub_pos.mpr hp'
    positivity
  exact hpos.ne' (he.symm.trans ((Density.traceDistance_eq_zero_iff _ _).mpr hc))

/-- A common-label mixture broadcasts both marginals with a calculable joint error. -/
theorem broadcastMixtures (ρ σ : Density H) (h : ρ.fidelity σ = 0) :
    ∃ Φ : QuantumChannel H (H ⊗ H), ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
      let μ := Density.mix p hp hp' ρ σ
      (Φ.map μ).partialTraceRight = μ ∧ (Φ.map μ).partialTraceLeft = μ ∧
        (Φ.map μ).traceDistance (μ.tensor μ) = 2 * p * (1 - p) :=
  QuantumChannel.exists_broadcasting_mixtures h

/-- At least one density defeats every proposed uniform error strictly below a quarter. -/
theorem approximateCloning (Φ : QuantumChannel H (H ⊗ H)) (hd : 2 ≤ Module.finrank ℂ H.state) :
    (∃ ρ, 1 / 4 ≤ (Φ.map ρ).traceDistance (ρ.tensor ρ)) ∧
    ∀ (ρ σ : Density H) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
      let μ := Density.mix p hp hp' ρ σ
      2 * p * (1 - p) * ρ.traceDistance σ ^ 2 ≤
        (Φ.map μ).traceDistance (μ.tensor μ) +
          (p * (Φ.map ρ).traceDistance (ρ.tensor ρ) +
            (1 - p) * (Φ.map σ).traceDistance (σ.tensor σ)) :=
  ⟨Φ.exists_quarter_le_cloningError hd, Φ.le_cloningError_mix_add⟩

/-- Test product targets for mixed signals and compare just the marginals for pure signals. -/
theorem probeDisturbance (Φ : QuantumChannel H (H ⊗ K)) (ρ σ : Density H) (τ υ : Density K) :
    Real.arccos (ρ.fidelity σ * τ.fidelity υ) - Real.arccos (ρ.fidelity σ) ≤
      Real.arccos ((Φ.map ρ).fidelity (ρ.tensor τ)) +
        Real.arccos ((Φ.map σ).fidelity (σ.tensor υ)) ∧
    (0 < ρ.fidelity σ → Φ.map ρ = ρ.tensor τ → Φ.map σ = σ.tensor υ → τ = υ) ∧
    (ρ.IsPure → σ.IsPure → 0 < ρ.fidelity σ →
      (Φ.map ρ).partialTraceRight = ρ → (Φ.map σ).partialTraceRight = σ →
      (Φ.map ρ).partialTraceLeft = (Φ.map σ).partialTraceLeft) :=
  ⟨Φ.probe_angle_gap_le ρ σ τ υ, fun h hρ hσ => Φ.probe_eq_of_map_tensor h hρ hσ,
    fun hρ hσ h => Φ.partialTraceLeft_eq_of_undisturbed hρ hσ h⟩

/-- A difference in one outcome probability suffices to certify signal disturbance. -/
theorem instrumentDisturbance {ι : Type*} [Fintype ι] (I : Instrument H H ι)
    (ρ σ : Density H) (hρ : ρ.IsPure) (hσ : σ.IsPure) (h : 0 < ρ.fidelity σ) :
    (I.toChannel.map ρ = ρ → I.toChannel.map σ = σ → ∀ i, I.probability ρ i = I.probability σ i) ∧
    (∀ i, I.probability ρ i ≠ I.probability σ i →
      I.toChannel.map ρ ≠ ρ ∨ I.toChannel.map σ ≠ σ) :=
  ⟨fun h₁ h₂ => congrFun (I.probability_eq_of_undisturbed hρ hσ h h₁ h₂),
    fun _ hi => I.disturbed_of_probability_ne hρ hσ h hi⟩

/-- The marginal criterion fails if either signal can be mixed. This example keeps positive
fidelity and preserves both signals while producing different probe densities. -/
theorem mixedProbeExample :
    ∃ (Φ : QuantumChannel Qubit (Qubit ⊗ Qubit)) (ρ μ : Density Qubit),
      ρ.IsPure ∧ ¬μ.IsPure ∧ ρ.fidelity μ ^ 2 = 1 / 2 ∧
      (Φ.map ρ).partialTraceRight = ρ ∧ (Φ.map μ).partialTraceRight = μ ∧
      (Φ.map ρ).partialTraceLeft ≠ (Φ.map μ).partialTraceLeft ∧
      (Φ.map μ).traceDistance (μ.tensor μ) = 1 / 2 := by
  let u := UnitState.ofBasis (ZBasis 2) 0
  let v := UnitState.ofBasis (ZBasis 2) 1
  let ρ := Density.pure u
  let μ := Density.mix (1 / 2) (by norm_num) (by norm_num) ρ (Density.pure v)
  have h : (Density.pure u).fidelity (Density.pure v) = 0 := by
    simp [u, v, Density.fidelity_pure_pure, (ZBasis 2).inner_eq_ite]
  obtain ⟨Φ, hb⟩ := QuantumChannel.exists_broadcasting_mixtures h
  have he := hb 1 zero_le_one le_rfl
  simp only [Density.mix_one] at he
  obtain ⟨h₁, h₂, hc⟩ := hb (1 / 2) (by norm_num) (by norm_num)
  have hf : ρ.fidelity μ ^ 2 = 1 / 2 := by
    rw [Density.pure_fidelity_sq, Density.expectation_mix,
      ← Density.pure_fidelity_sq, ← Density.pure_fidelity_sq, Density.fidelity_self, h]
    norm_num
  have hn : ρ ≠ μ := by
    intro eq
    rw [eq, Density.fidelity_self] at hf
    norm_num at hf
  have hne : (Φ.map ρ).partialTraceLeft ≠ (Φ.map μ).partialTraceLeft :=
    fun eq => hn (he.2.1.symm.trans (eq.trans h₂))
  refine ⟨Φ, ρ, μ, Density.isPure_pure u, ?_, hf, he.1, h₁, hne, hc.trans (by norm_num)⟩
  have hp : 0 < ρ.fidelity μ := by
    refine lt_of_le_of_ne (ρ.fidelity_nonneg μ) fun hz => ?_
    rw [← hz] at hf
    norm_num at hf
  exact fun hm => hne (Φ.partialTraceLeft_eq_of_undisturbed (Density.isPure_pure u) hm hp he.1 h₁)

section Discrimination

variable {ι : Type*} [Fintype ι]

/-- Express identification in terms of actual probabilities, including zero false positives. -/
private theorem Discrimination.correct_iff (M : POVM H (Option ι)) (ρ : ι → Density H) :
    (∀ i, 0 < M.probability (ρ i) (some i) ∧
      ∀ j, j ≠ i → M.probability (ρ j) (some i) = 0) ↔ M.IsUnambiguous ρ := by
  refine ⟨fun h i j => ⟨?_, ?_⟩, fun h i => ⟨(h i i).mpr rfl, fun _ => h.probability_eq_zero⟩⟩
  · intro hp
    by_contra hne
    exact hp.ne' ((h i).2 j hne)
  · rintro rfl
    exact (h _).1

/-- Exercise 2.64 with necessity as well as sufficiency, for any finite label type. -/
theorem pureDiscrimination (v : ι → UnitState H) :
    (∃ M : POVM H (Option ι), ∀ i, 0 < M.probability (Density.pure (v i)) (some i) ∧
      ∀ j, j ≠ i → M.probability (Density.pure (v j)) (some i) = 0) ↔
      LinearIndependent ℂ (fun i => (v i).val) := by
  rw [← POVM.exists_isUnambiguous_pure_iff]
  exact exists_congr fun M => Discrimination.correct_iff M _

/-- Each range must contain a vector outside the span of all the other ranges.
A feasible family cannot have more labels than the dimension. -/
theorem mixedDiscrimination (ρ : ι → Density H) :
    let feasible := ∃ M : POVM H (Option ι), ∀ i, 0 < M.probability (ρ i) (some i) ∧
      ∀ j, j ≠ i → M.probability (ρ j) (some i) = 0
    (feasible ↔ ∀ i, ∃ x ∈ LinearMap.range (ρ i).op,
      x ∉ ⨆ j, ⨆ _ : j ≠ i, LinearMap.range (ρ j).op) ∧
    (feasible → Fintype.card ι ≤ Module.finrank ℂ H.state) := by
  dsimp only
  simp_rw [Discrimination.correct_iff]
  refine ⟨?_, fun ⟨_, h⟩ => h.card_le_finrank⟩
  rw [POVM.exists_isUnambiguous_iff]
  exact forall_congr' fun _ => not_le_iff_exists_mem_notMem

/-- Compare the explicit detector with any feasible one and bound the latter on each pair. -/
theorem discriminationBounds (ρ : ι → Density H) (M : POVM H (Option ι))
    (h : ∀ i, 0 < M.probability (ρ i) (some i) ∧
      ∀ j, j ≠ i → M.probability (ρ j) (some i) = 0) :
    (∀ i, M.probability (ρ i) (some i) / Fintype.card ι ≤
      (POVM.discrimination ρ).probability (ρ i) (some i)) ∧
    ∀ i j, i ≠ j →
      (ρ i).fidelity (ρ j) ^ 2 ≤ M.probability (ρ i) none * M.probability (ρ j) none ∧
      (M.probability (ρ i) (some i) + M.probability (ρ j) (some j)) / 2 ≤
        1 - (ρ i).fidelity (ρ j) := by
  have hm := (Discrimination.correct_iff M ρ).mp h
  refine ⟨fun i => ?_, fun _ _ hij =>
    ⟨hm.fidelity_sq_le_mul_inconclusive hij, hm.average_success_le_one_sub_fidelity hij⟩⟩
  have : Nonempty ι := ⟨i⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact hm.success_le_card_mul_discrimination i

end Discrimination

section SquareRootDecoder

variable {ι : Type*} [Fintype ι]

/-- Check the actual effects against inverse square roots on the support. Sandwiching
by the square root of the mixture must recover the prior-weighted inputs. -/
theorem squareRootEffects (e : Ensemble H ι) (σ : Density H) :
    let W := e.mix.spectralMap (fun x => (Real.sqrt x)⁻¹)
    W * e.mix.op * W = e.mix.support.starProjection.toLinearMap ∧
    (e.prettyGood.probability σ none = 0 ↔
      LinearMap.range σ.op ≤ LinearMap.range e.mix.op) ∧
    ∀ i, e.prettyGood.op (some i) = W * (e.weight i • (e.state i).op) * W ∧
      e.mix.op.sqrt * e.prettyGood.op (some i) * e.mix.op.sqrt =
        e.weight i • (e.state i).op := by
  refine ⟨e.mix.invSqrt_mul_op_mul_invSqrt, e.probability_prettyGood_none_eq_zero_iff σ,
    fun i => ⟨?_, e.sqrt_mul_prettyGood_mul_sqrt i⟩⟩
  rw [e.prettyGood_op_some, mul_smul_comm, smul_mul_assoc]
  rfl

/-- Audit the input-output joint law, including pairs with one or both priors zero. -/
theorem squareRootOutcomes [DecidableEq ι] (e : Ensemble H ι) (i j : ι) :
    let p := fun a b => e.prettyGood.probability (e.state a) (some b)
    e.prettyGood.probability e.mix (some i) = e.weight i ∧
    e.weight i * p i j = e.weight j * p j i ∧
    (e.weight i * p i j) ^ 2 ≤ (e.weight i * p i i) * (e.weight j * p j j) ∧
    e.weight i ≤ p i i ∧
    (0 < e.weight i → e.prettyGood.probability (e.state i) none = 0 ∧
      1 - p i i = ∑ k ∈ Finset.univ.erase i, p i k) := by
  refine ⟨e.probability_prettyGood_mix i, e.prettyGood_detailedBalance i j,
    e.prettyGood_confusion_sq_le i j, e.weight_le_prettyGood_probability i, fun hi => ?_⟩
  exact ⟨(e.probability_prettyGood_none_eq_zero_iff _).mpr (e.range_state_le_range_mix i hi.ne'),
    e.prettyGood_error_eq_sum i hi.ne'⟩

/-- Compare weighted Born probabilities directly. The first competitor can have arbitrary
extra outcomes. For an optional-label decoder also compare total error probabilities. -/
theorem squareRootSuccess {κ : Type*} [Fintype κ] (e : Ensemble H ι) (M : POVM H κ)
    (f : ι ↪ κ) (N : POVM H (Option ι)) :
    let s := ∑ i, e.weight i * e.prettyGood.probability (e.state i) (some i)
    (∑ i, e.weight i * M.probability (e.state i) (f i)) ^ 2 ≤ s ∧
      1 - s ≤ 2 * (1 - ∑ i, e.weight i * N.probability (e.state i) (some i)) :=
  ⟨e.success_sq_le_prettyGood M f, e.prettyGood_error_le_twice N⟩

end SquareRootDecoder

/-- Check the channel action on arbitrary operators and use the textbook trace order. -/
theorem krausFidelityConcentration {ι : Type*} [Fintype ι] (k : ι) (ρ : Density H)
    (Φ : QuantumChannel H H) (f : ι → Operator H)
    (hf : Φ.toSuperoperator = Superoperator.kraus f) :
    ∃ g : ι → Operator H, (∀ A, Φ.toSuperoperator A = ∑ i, g i ∘ₗ A ∘ₗ (g i).adjoint) ∧
      (∀ i, i ≠ k → (ρ.op * g i).trace = 0) ∧
      ρ.entanglementFidelity Φ = ‖(ρ.op * g k).trace‖ ^ 2 := by
  obtain ⟨g, hg, hz, he⟩ := ρ.exists_kraus_entanglementFidelity_eq Φ f hf k
  have ht (i : ι) : (ρ.op * g i).trace = ρ.expectationComplex (g i) :=
    LinearMap.trace_mul_comm ℂ _ _
  refine ⟨g, fun A => (LinearMap.congr_fun hg A).trans (Superoperator.kraus_apply g A),
    fun i hi => (ht i).trans (hz i hi), ?_⟩
  rw [ht, he]

/-- Compare the average of squared state fidelities with the purification guarantee.
Labels of probability zero impose no recovery condition. -/
theorem ensembleFidelity {ι : Type*} [Fintype ι] (e : Ensemble H ι) (Φ : QuantumChannel H H) :
    let a := ∑ i, e.weight i * (e.state i).fidelity (Φ.map (e.state i)) ^ 2
    e.mix.entanglementFidelity Φ ≤ a ∧ a ≤ 1 ∧
      (a = 1 ↔ ∀ i, e.weight i ≠ 0 → Φ.map (e.state i) = e.state i) := by
  simp only [Density.fidelity_comm (e.state _) (Φ.map _),
    ← (e.weight_nonneg _).lt_iff_ne']
  exact ⟨e.entanglementFidelity_le_averageFidelity Φ, e.averageFidelity_le_one Φ.map,
    e.averageFidelity_eq_one_iff Φ.map⟩

/-- A random phase flip preserves both emitted states while the entanglement fidelity
of their equal mixture ranges from one to zero. -/
theorem phaseFlipFidelityGap (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    let e := Ensemble.ofWeights (fun _ : Fin 2 => (1 / 2 : ℝ)) (by intros; norm_num)
      (by norm_num [Fin.sum_univ_two]) (fun i => Density.pure (UnitState.ofBasis b i))
    let Φ := phaseFlip b p h₀ h₁
    e.averageFidelity Φ.map = 1 ∧ e.mix.entanglementFidelity Φ = 1 - p := by
  intro e Φ
  constructor
  · apply (e.averageFidelity_eq_one_iff _).mpr
    intro i _
    exact (map_phaseFlip_eq_self_iff b p h₀ h₁ _).mpr (.inr (Density.ext (dephase_outer b i)))
  let Z := (phaseFlipZ b).val
  have hz : e.mix.expectationComplex Z = 0 := by
    rw [Ensemble.expectationComplex_mix]
    change ∑ i, (1 / 2 : ℝ) •
      (Density.pure (UnitState.ofBasis b i)).expectationComplex Z = 0
    simp [Fin.sum_univ_two, Z, phaseFlipZ_val, Density.expectationComplex_pure,
      Operator.outer_apply, b.inner_eq_ite]
  let f := fun i : Fin 2 => (Real.sqrt (![1 - p, p] i) : ℂ) • (![1, phaseFlipZ b] i).val
  have hs (c : ℂ) (A : Operator H) :
      e.mix.expectationComplex (c • A) = c * e.mix.expectationComplex A := by
    simp [Density.expectationComplex, Operator.trace]
  rw [Density.entanglementFidelity_eq_sum _ Φ f rfl, Fin.sum_univ_two]
  simp only [f, hs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hz]
  simp [Real.sq_sqrt (sub_nonneg.mpr h₁)]

/-- Above the entropy rate choose the code before choosing the block ensemble. -/
theorem ensembleCompression (ρ : Density H) {R ε : ℝ}
    (hr : ρ.vonNeumannEntropy < R * Real.log 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∃ (K : Qudit) (E : QuantumChannel (Qudit.tensorCopies H (n + 1)) K)
      (D : QuantumChannel K (Qudit.tensorCopies H (n + 1))),
      Module.finrank ℂ K.state ≤ 2 ^ ⌊(n + 1 : ℝ) * R⌋₊ ∧
        ∀ {ι : Type*} [Fintype ι] (e : Ensemble (Qudit.tensorCopies H (n + 1)) ι),
          e.mix = ρ.tensorCopies (n + 1) →
            1 - ε ≤ ∑ i, e.weight i * (D.map (E.map (e.state i))).fidelity (e.state i) ^ 2 := by
  simpa only [Ensemble.averageFidelity, QuantumChannel.map_comp] using
    (ρ.reliablyCompressible_of_vonNeumannEntropy_lt hr).eventually_averageFidelity he

/-- Nielsen and Chuang, Problem 9.3, in terms of losses. The reference can be
arbitrarily large and the joint input need not be a purification. -/
theorem subspaceFidelity (ρ : Density H) (Φ : QuantumChannel H H) {η : ℝ}
    (h : ∀ σ : Density H, σ.IsPure → σ.AbsolutelyContinuous ρ →
      1 - (Φ.map σ).fidelity σ ^ 2 ≤ η) :
    1 - ρ.entanglementFidelity Φ ≤ 3 * η / 2 ∧
      ∀ (R : Qudit) (ω : Density (H ⊗ R)), ω.partialTraceRight = ρ →
        1 - ((Φ.tensor (QuantumChannel.id R)).map ω).fidelity ω ^ 2 ≤ 3 * η / 2 := by
  constructor
  · exact sub_le_comm.mpr (ρ.le_entanglementFidelity_of_forall_pure Φ fun σ hs ha =>
      sub_le_comm.mp (h σ hs ha))
  · intro R ω he
    exact sub_le_comm.mpr (ω.le_fidelity_sq_tensor_id_of_forall_pure Φ fun σ hs ha =>
      sub_le_comm.mp (h σ hs (he ▸ ha)))

/-- A uniform guarantee in root fidelity still controls arbitrary joint inputs. -/
theorem referenceFidelity (Φ : QuantumChannel H H) {ε : ℝ} (hε : ε ≤ 1)
    (h : ∀ σ : Density H, 1 - ε ≤ (Φ.map σ).fidelity σ)
    (R : Qudit) (ω : Density (H ⊗ R)) :
    Real.sqrt (1 - 3 * (1 - (1 - ε) ^ 2) / 2) ≤
      ((Φ.tensor (QuantumChannel.id R)).map ω).fidelity ω := by
  have ha : Φ.Approximates (QuantumChannel.id H) ε := by
    simpa only [Approximates, QuantumChannel.map_id] using h
  simpa only [sub_sub_cancel, QuantumChannel.map_id] using ha.tensor_id_of_id hε R ω

/-- The purity formula, the dimension bound and attainment at equal dimensions. -/
theorem depolarizingFidelity (hd : Module.finrank ℂ H.state ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let Φ := depolarizing H hd p hp₀ hp₁
    let d : ℝ := Module.finrank ℂ H.state
    (∀ ρ : Density H, ρ.entanglementFidelity Φ = 1 - p + p * ρ.purity / d) ∧
      (∀ (R : Qudit) (ω : Density (H ⊗ R)),
        1 - p + p / d ^ 2 ≤ ((Φ.tensor (QuantumChannel.id R)).map ω).fidelity ω ^ 2) ∧
      ∃ ω : Density (H ⊗ H),
        ((Φ.tensor (QuantumChannel.id H)).map ω).fidelity ω ^ 2 = 1 - p + p / d ^ 2 := by
  refine ⟨fun ρ => ?_, fun _ => le_fidelity_sq_depolarizing_tensor_id hd p hp₀ hp₁,
    (isLeast_fidelity_sq_depolarizing_tensor_id hd p hp₀ hp₁).1⟩
  rw [entanglementFidelity_depolarizing, mul_div_assoc]

/-- Every positive qubit replacement probability saturates the factor three halves. -/
theorem subspaceFidelitySharp (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let hd : Module.finrank ℂ Qubit.state ≠ 0 := by simp [Qubit, finrank_std]
    let Φ := depolarizing Qubit hd p hp₀ hp₁
    (∀ σ : Density Qubit, σ.IsPure → 1 - (Φ.map σ).fidelity σ ^ 2 = p / 2) ∧
      1 - (Density.maximallyMixed Qubit hd).entanglementFidelity Φ = 3 * (p / 2) / 2 := by
  have hd : Module.finrank ℂ Qubit.state = 2 := finrank_std 2
  constructor
  · rintro _ ⟨u, rfl⟩
    rw [fidelity_sq_depolarizing_pure, hd]
    push_cast
    ring
  · rw [entanglementFidelity_depolarizing, Density.purity_maximallyMixed, hd]
    push_cast
    ring

/-- Forgetting labels costs at most the unmatched mass plus the distances on common mass.
The fidelity guarantee uses the geometric mean of the two weights at every label. -/
theorem ensembleMixtureBounds {ι : Type*} [Fintype ι] (e f : Ensemble H ι) :
    e.mix.traceDistance f.mix ≤ (∑ i, |e.weight i - f.weight i|) / 2 +
      ∑ i, min (e.weight i) (f.weight i) * (e.state i).traceDistance (f.state i) ∧
    (∑ i, Real.sqrt (e.weight i) * Real.sqrt (f.weight i) *
      (e.state i).fidelity (f.state i)) ≤ e.mix.fidelity f.mix := by
  refine ⟨Density.traceDistance_mixture_le_sum_min_mul e.weight f.weight
    e.weight_nonneg f.weight_nonneg e.sum_weight f.sum_weight e.state f.state, ?_⟩
  simp_rw [← Real.sqrt_mul (e.weight_nonneg _)]
  exact Density.sum_sqrt_mul_fidelity_le_fidelity_mixture e.weight f.weight
    e.weight_nonneg f.weight_nonneg e.sum_weight f.sum_weight e.state f.state

/-- Perfect readout preserves total variation and classical overlap under preparation. -/
theorem distinguishableMixtures {ι : Type*} [Fintype ι] (ρ : ι → Density H)
    (M : POVM H ι) (h : ∀ i, M.probability (ρ i) i = 1) (p q : Convexity.StdSimplex ℝ ι) :
    let μ := Density.mixtureOfDistribution p ρ
    let ν := Density.mixtureOfDistribution q ρ
    μ.traceDistance ν = (∑ i, |p.weights i - q.weights i|) / 2 ∧
      μ.fidelity ν = ∑ i, Real.sqrt (p.weights i * q.weights i) :=
  ⟨M.traceDistance_mixture_of_perfect h p.weights q.weights p.weights_nonneg q.weights_nonneg
      p.total_of_fintype q.total_of_fintype,
    M.fidelity_mixture_of_perfect h p.weights q.weights p.weights_nonneg q.weights_nonneg
      p.total_of_fintype q.total_of_fintype⟩

end FQFP.Audit
