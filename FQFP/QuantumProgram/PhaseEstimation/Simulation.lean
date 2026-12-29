/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

module

import FQFP.CQM.Qudit.State.Spectral.EnergyProjection
public import FQFP.QuantumProgram.Circuit.ControlledPhase
public import FQFP.QuantumProgram.PhaseEstimation.Tail

/-!
# Controlled simulation in a phase measurement

The identity component is a deterministic phase shift on the active control. The residual
evolution uses the physical time with the opposite sign in the library's Schrödinger convention.
Reference systems and the common processing of measurement records are explicit.
-/

@[expose] public noncomputable section

namespace QuantumProgram.PhaseEstimation

open CategoryTheory MonoidalCategory Qudit Qudit.Qubit Qudit.QuantumChannel
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] {H : Qudit}

/-- Strengths of the nonidentity part of the normalized Hamiltonian. -/
def strengths (h : ι → ℝ) (i : ι) := h i / (2 * ∑ k, h k)

lemma sum_strengths (h : ι → ℝ) (hpos : 0 < ∑ i, h i) :
    ∑ i, strengths h i = 1 / 2 := by
  simp only [strengths, ← Finset.sum_div]
  field_simp

/-- The nonidentity normalized Hamiltonian is the original weighted sum divided by `2 λ`. -/
lemma sum_strengths_smul (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) :
    ∑ i, strengths h i • K i = (2 * ∑ i, h i)⁻¹ • ∑ i, h i • K i := by
  simp only [Finset.smul_sum, smul_smul, strengths, div_eq_mul_inv, mul_comm (2 * ∑ i, h i)⁻¹]

/-- Energy eigenvectors survive normalization with residual eigenvalue `E / (2 λ)`. -/
lemma normalized_eigen (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
    {v : H.state} {E : ℝ} (hv : (∑ i, h i • K i).val v = (E : ℂ) • v) :
    (∑ i, strengths h i • K i).val v = ((E / (2 * ∑ i, h i) : ℝ) : ℂ) • v := by
  rw [sum_strengths_smul]
  change (2 * ∑ i, h i)⁻¹ • ((∑ i, h i • K i).val v) = _
  rw [hv, ← Complex.coe_smul, smul_smul]
  push_cast
  congr 1
  ring

/-- A library rotation at negative time acts with the positive exponential on an eigenvector. -/
theorem rotation_eigen {B : selfAdjoint (Operator H)} {v : H.state} {e : ℝ}
    (hv : B.val v = (e : ℂ) • v) (t : ℝ) :
    (hamiltonianRotation B (-t)).val v = Complex.exp (((t * e : ℝ) : ℂ) * Complex.I) • v := by
  let T := -t • hamiltonianGenerator B
  let z : ℂ := (t * e : ℝ) * Complex.I
  have he : T v = z • v := by
    change (-t : ℝ) • (-Complex.I • B.val v) = _
    rw [hv, ← Complex.coe_smul, smul_smul, smul_smul]
    dsimp [z]
    push_cast
    congr 1
    ring
  rw [hamiltonianRotation_val]
  exact Operator.exp_apply_of_eigenvector he

/-- Controlled residual eigenphase followed by the identity component on the active control. -/
theorem shifted_eigenphase (U : Operator H) {v : H.state} {θ t : ℝ}
    (hv : U v = Complex.exp (θ * Complex.I) • v) (a : ℝ) :
    (Operator.tensor (phaseShift (t / 2)).asHom.hom 1)
      (controlledOp U ((phaseState a).val ⊗ₜ[ℂ] v)) =
        (phaseState (a + θ + t / 2)).val ⊗ₜ[ℂ] v := by
  rw [controlledOp_tmul_eigen U hv, phaseShift_phaseState]
  change TensorProduct.map _ _ _ = _
  rw [TensorProduct.map_tmul, phaseShift_phaseState]
  rfl

/-- One stage, including the phase from the identity part of the Hamiltonian. -/
def stage (H : Qudit) (R : Qudit) (t : ℝ) (Φ : QuantumChannel (Qubit ⊗ H) (Qubit ⊗ H)) :=
  ((ofIsometry (phaseShift (t / 2)).asHom).tensor (id H)).comp Φ |>.tensor (id R)

variable (K : ι → selfAdjoint (Operator H)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)

/-- Averaged stage on the control, target and an arbitrary reference. -/
def sampledStage (R : Qudit) (t ε : ℝ) :=
  stage H R t (qDriftAverage (controlledHamiltonian H ∘ K) w hw (-t) ε)

/-- Exact residual rotation on the same registers. -/
def idealStage (R : Qudit) (t : ℝ) :=
  stage H R t (ofUnitary (hamiltonianRotation (∑ i, w i • controlledHamiltonian H (K i)) (-t)))

/-- The ideal lifted residual rotation has the two controlled blocks. -/
lemma ideal_residual (t : ℝ) :
    (hamiltonianRotation (∑ i, w i • controlledHamiltonian H (K i)) (-t)).val =
      controlledOp (hamiltonianRotation (∑ i, w i • K i) (-t)).val := by
  rw [← hamiltonianRotation_controlledHamiltonian, map_sum]
  simp only [map_smul]

/-- The qDRIFT reference-system estimate survives the common control phase at any stage time. -/
theorem stage_traceDistance_le (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (R : Qudit) {t ε : ℝ} (hε : 0 < ε) (ρ : Density ((Qubit ⊗ H) ⊗ R)) :
    ((sampledStage K w hw R t ε).map ρ).traceDistance ((idealStage K w R t).map ρ) ≤ ε := by
  let C := controlledHamiltonian H ∘ K
  let A := qDriftAverage C w hw (-t) ε
  let U := ofUnitary (hamiltonianRotation (∑ i, w i • C i) (-t))
  let D := (ofIsometry (phaseShift (t / 2)).asHom).tensor (id H)
  have he (Φ : QuantumChannel (Qubit ⊗ H) (Qubit ⊗ H)) :
      stage H R t Φ = (D.tensor (id R)).comp (Φ.tensor (id R)) := by
    rw [← QuantumChannel.tensor_comp, id_comp]
    rfl
  change ((stage H R t A).map ρ).traceDistance ((stage H R t U).map ρ) ≤ ε
  rw [he, he, map_comp, map_comp]
  exact ((D.tensor (id R)).traceDistance_map_le _ _).trans
    (traceDistance_qDriftAverage_tensor_id_map_le C w hw
      (fun i => (norm_controlledHamiltonian_le (K i)).trans (hK i)) (-t) hε R ρ)

/-- A common readout adds at most the trace-distance error to the ideal failure budget. -/
theorem success_of_traceDistance_le {α : Type*} [Fintype α] (M : POVM H α) (good : Finset α)
    {ρ σ : Density H} {p ε P : ℝ} (ht : ρ.traceDistance σ ≤ ε)
    (hi : 1 - p ≤ ∑ y ∈ good, M.probability σ y) (hb : p + ε ≤ P) :
    1 - P ≤ ∑ y ∈ good, M.probability ρ y := by
  have h := M.sum_probability_le_add_traceDistance σ ρ good
  rw [Density.traceDistance_comm] at h
  linarith only [h, ht, hi, hb]

/-- Success probability after replacing every ideal stage, with common control logic and readout. -/
theorem success_of_stage_errors {S : ℕ → Qudit}
    (Φ Ψ : ∀ j, QuantumChannel (S j) (S (j + 1))) (ε : ℕ → ℝ)
    (he : ∀ j (τ : Density (S j)), ((Φ j).map τ).traceDistance ((Ψ j).map τ) ≤ ε j)
    (ρ : Density (S 0)) (m : ℕ) {α : Type*} [Fintype α] (M : POVM (S m) α)
    (good : Finset α) {p P : ℝ}
    (hi : 1 - p ≤ ∑ y ∈ good, M.probability (trajectory Ψ ρ m) y)
    (hb : p + 2 * ∑ j ∈ Finset.range m, ε j ≤ P) :
    1 - P ≤ ∑ y ∈ good, M.probability (trajectory Φ ρ m) y := by
  have ht := traceDistance_trajectory_le Φ Ψ ε he ρ ρ m
  rw [Density.traceDistance_self, zero_add] at ht
  apply success_of_traceDistance_le M good ht hi
  linarith only [hb, (Density.traceDistance_nonneg _ _).trans ht]

end QuantumProgram.PhaseEstimation
