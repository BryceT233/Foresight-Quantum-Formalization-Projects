/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.Capacity.ProductStateCapacity
import FQFP.CQM.Qudit.Channel.Capacity.Recovery
import FQFP.CQM.Qudit.Channel.Depolarizing
import FQFP.CQM.Qudit.Channel.KrausRank
import FQFP.CQM.Qudit.Channel.Relaxation
import FQFP.CQM.Qudit.Error.AmplitudeDamping
import FQFP.CQM.Qudit.ErrorCorrection.DualRail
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

end FQFP.Audit
