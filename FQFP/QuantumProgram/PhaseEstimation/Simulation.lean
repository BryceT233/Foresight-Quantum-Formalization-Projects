/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

module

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
  have hp (n : ℕ) : (T ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, he, map_smul, ih, smul_smul, pow_succ']
  let ev := (LinearMap.applyₗ (R := ℂ) (M₂ := H.state) v).toContinuousLinearMap
  have h₁ := (NormedSpace.expSeries_summable' (𝕂 := ℂ) T).hasSum.mapL ev
  have h₂ := (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).hasSum.smul_const v
  rw [hamiltonianRotation_val, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ,
    NormedSpace.exp_eq_tsum ℂ]
  apply h₁.unique
  convert h₂ using 1
  funext n
  rw [map_smul]
  change _ • (T ^ n) v = _ • v
  rw [hp, smul_smul]
  rfl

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

/-- At every positive stage time, the M3 reference-system estimate survives the control phase. -/
theorem stage_traceDistance_le (hK : ∀ i, ‖(K i).val‖ ≤ 1) (hs : 0 < ∑ i, w i)
    (R : Qudit) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (ρ : Density ((Qubit ⊗ H) ⊗ R)) :
    ((sampledStage K w hw R t ε).map ρ).traceDistance ((idealStage K w R t).map ρ) ≤ ε := by
  let C := controlledHamiltonian H ∘ K
  let A := qDriftAverage C w hw (-t) ε
  let U := ofUnitary (hamiltonianRotation (∑ i, w i • C i) (-t))
  let D := (ofIsometry (phaseShift (t / 2)).asHom).tensor (id H)
  have he (Φ : QuantumChannel (Qubit ⊗ H) (Qubit ⊗ H)) :
      stage H R t Φ = (D.tensor (id R)).comp (Φ.tensor (id R)) := by
    ext1
    change Superoperator.tensor (_ ∘ₗ _) LinearMap.id = _
    rw [← LinearMap.id_comp (LinearMap.id : Operator R →ₗ[ℂ] Operator R),
      Superoperator.tensor_comp]
    rfl
  change ((stage H R t A).map ρ).traceDistance ((stage H R t U).map ρ) ≤ ε
  rw [he, he, map_comp, map_comp]
  apply ((D.tensor (id R)).traceDistance_map_le _ _).trans
  change LinearMap.traceNorm (A.toSuperoperator.amplify R ρ.op -
    U.toSuperoperator.amplify R ρ.op) / 2 ≤ ε
  have ha : (∑ i, w i) * -t ≠ 0 := mul_ne_zero hs.ne' (neg_ne_zero.mpr ht.ne')
  dsimp only [A]
  rw [toSuperoperator_qDriftAverage_eq_pow C w hw _ _ hs]
  have hb := traceNorm_amplify_qDriftStep_pow_sub_le C w hw hs
    (fun i => (norm_controlledHamiltonian_le (K i)).trans (hK i)) (-t)
    (qDriftSteps_pos ha hε) R ρ.op
  rw [ρ.traceNorm_op, mul_one] at hb
  have hc := qDriftSteps_error_le ha hε
  dsimp only [U]
  refine (div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2)).trans (le_trans ?_ hc)
  exact le_of_eq (by ring)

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
  have h := abs_le.mp ((M.abs_sum_probability_sub_le_traceDistance _ _ good).trans ht)
  have hn := (Density.traceDistance_nonneg _ _).trans ht
  linarith [h.1]

end QuantumProgram.PhaseEstimation
