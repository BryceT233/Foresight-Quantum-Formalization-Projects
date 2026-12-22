/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch5/Exercise5_6.lean, qftApprox_gateError_mem_Icc.
AxQM/Concrete/QftGateCircuitAllOnes.lean, qftGateCircuitPerturbed_allOnes_dist_ge.
AxQM/Concrete/QftCoherentError.lean, phaseProdVec_scaled_dist_ge.
We perturb FQFP's register circuit and bound the overlap by conjugation symmetry.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Fourier.Operator
public import FQFP.CQM.Qudit.State.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Coherent phase errors in the Fourier circuit

Nielsen and Chuang, Exercise 5.6. Each controlled rotation receives the same
additive angle error. The Hadamards and final reversal remain exact.
-/

@[expose] public noncomputable section

open CategoryTheory Qudit Complex
open scoped TensorProduct ComplexConjugate

namespace QuantumProgram

namespace FourierLadder

private theorem rung_basis {n : ℕ} (i j : Fin n) (h : i < j) (θ : ℝ)
    (x : Fin n → Fin 2) :
    (phaseGate i j θ).toOperator (registerBasis (ZBasis 2) n x) =
      (if x i = 0 ∨ x j = 0 then 1 else exp (θ * I)) • registerBasis (ZBasis 2) n x := by
  rw [registerBasis_apply]
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i h).elim
    | succ j =>
      simp only [registerProductState_succ]
      let w := fun k : Fin n => UnitState.ofBasis (ZBasis 2) (x k.succ)
      let ψ := (registerProductState (fun _ => Qubit) w).val
      cases i using Fin.cases with
      | zero =>
        let V := (Register.site (fun _ : Fin n => Qubit) j).liftEnd (Qubit.phaseShift θ)
        have hv : V.asHom.hom ψ =
            (if x j.succ = 0 then 1 else exp (θ * I)) • ψ :=
          Register.liftEnd_site_productState_eigen _ _ _ _ (Qubit.phaseShift_basis θ _)
        change Qubit.controlledOp V.asHom.hom (ZBasis 2 (x 0) ⊗ₜ[ℂ] ψ) =
          (if x 0 = 0 ∨ x j.succ = 0 then 1 else exp (θ * I)) • (ZBasis 2 (x 0) ⊗ₜ[ℂ] ψ)
        rw [Qubit.controlledOp_basis, hv]
        by_cases hx : x 0 = 0
        · rw [ite_eq_left hx, ite_eq_left (Or.inl hx), one_smul]
        · simp only [ite_eq_right hx, or_iff_right hx, TensorProduct.tmul_smul]
      | succ i =>
        change (ZBasis 2 (x 0) ⊗ₜ[ℂ] (phaseGate i j θ).toOperator ψ) =
          (if x i.succ = 0 ∨ x j.succ = 0 then 1 else exp (θ * I)) •
            (ZBasis 2 (x 0) ⊗ₜ[ℂ] ψ)
        rw [← TensorProduct.tmul_smul]
        exact congrArg (fun v => ZBasis 2 (x 0) ⊗ₜ[ℂ] v)
          (ih i j (Fin.succ_lt_succ_iff.mp h) (Fin.tail x))

/-- A controlled phase is 1-Lipschitz in its angle, independently of register width. -/
theorem phaseGate_error_le {n : ℕ} (i j : Fin n) (h : i < j) (θ δ : ℝ) :
    ‖(phaseGate i j (θ + δ)).toOperator - (phaseGate i j θ).toOperator‖ ≤ |δ| := by
  let c := exp (θ * I) * (exp (I * δ) - 1) / 2
  have he : (phaseGate i j (θ + δ)).toOperator - (phaseGate i j θ).toOperator =
      c • ((phaseGate i j 0).toOperator - (phaseGate i j Real.pi).toOperator) := by
    apply (registerBasis (ZBasis 2) n).toBasis.ext
    intro x
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.sub_apply, LinearMap.smul_apply,
      rung_basis i j h, ofReal_zero, zero_mul, exp_zero, exp_pi_mul_I, ← sub_smul, smul_smul]
    split
    · simp
    · congr 1
      rw [ofReal_add, add_mul, exp_add]
      unfold c
      rw [mul_comm I (δ : ℂ)]
      ring
  have hb (t : ℝ) : ‖(phaseGate i j t).toOperator‖ ≤ 1 :=
    Operator.norm_unitary_le_one (phaseGate i j t).unitaryOperator
  rw [he, norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (hb 0) (hb _)))
    (norm_nonneg c)).trans ?_
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show ‖c‖ = ‖exp (I * δ) - 1‖ / 2 by
    simp [c], div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end FourierLadder

namespace FourierIteration

variable (n : ℕ) [NeZero n]

/-- Number of controlled rotations in the stage schedule. -/
def rotationCount (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, (m - 1 - k)

/-- Closed form of the triangular rotation count. -/
theorem rotationCount_eq (m : ℕ) : rotationCount m = m * (m - 1) / 2 := by
  rw [rotationCount, ← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun i => i) m

/-- Actual stage with an offset on each controlled rotation. -/
def shiftedStage (δ : ℝ) (k : ℕ) : UnitaryProgram (Memory n) :=
  stageProgramWith n (fun t => angle t + δ) k

/-- The perturbed program includes the same final wire reversal as the exact program. -/
def shiftedCircuit (δ : ℝ) : UnitaryProgram (Memory n) :=
  circuitProgramWith n (fun t => angle t + δ)

/-- Uniform upper bound without a small-angle restriction. -/
theorem shiftedCircuit_error_le (δ : ℝ) :
    ‖(shiftedCircuit n δ).toOperator - qftOp n‖ ≤ rotationCount n * |δ| := by
  rw [← qftCirOp_eq_qftOp]
  let M := (UnitaryProgram.gatePrefix (mirrorGate n) (n / 2)).unitaryOperator
  change ‖M.val * (UnitaryProgram.gatePrefix (shiftedStage n δ) n).toOperator -
    M.val * (UnitaryProgram.gatePrefix (stageProgram n) n).toOperator‖ ≤ _
  rw [← mul_sub, CStarRing.norm_coe_unitary_mul, rotationCount, Nat.cast_sum, Finset.sum_mul]
  apply UnitaryProgram.gatePrefix_error_le
  intro k _
  let a := rungGateWith n (fun t => angle t + δ) k
  let U := (hadamardGate n k).unitaryOperator
  change ‖(UnitaryProgram.gatePrefix a (n - 1 - k)).toOperator * U.val -
    (UnitaryProgram.gatePrefix (rungGate n k) (n - 1 - k)).toOperator * U.val‖ ≤ _
  rw [← sub_mul, CStarRing.norm_mul_coe_unitary]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    UnitaryProgram.gatePrefix_error_le a (rungGate n k) (n - 1 - k) (fun _ => |δ|)
      (fun t ht => FourierLadder.phaseGate_error_le _ _ (control_lt_target ht) (angle t) δ)

private def outputPhase (δ : ℝ) (i : Fin n) : ℝ :=
  suffixAngle (fun _ : Fin n => 1) i + (n - 1 - i.val : ℕ) * δ

private theorem allOnes (δ : ℝ) :
    (shiftedCircuit n δ).toOperator (registerBasis (ZBasis 2) n (fun _ => 1)) =
      (product ((fun i => Qubit.phaseState (outputPhase n δ i)) ∘ Fin.rev)).val := by
  apply circuitProgramWith_basis _ (fun t => angle t + δ) (outputPhase n δ)
  intro k hk
  have hc : (control n k).val = k := Nat.mod_eq_of_lt hk
  rw [outputPhase, hc, ← partialAngle_full _ k hk]
  simp [partialAngle, partialAngleWith, Finset.sum_add_distrib, add_assoc]

private lemma phase_overlap (θ d : ℝ) :
    inner ℂ (Qubit.phaseState θ).val (Qubit.phaseState (θ + d)).val =
      exp (d * I) * conj (inner ℂ (Qubit.phaseState θ).val (Qubit.phaseState (θ + d)).val) := by
  have he (t : ℝ) : exp (t * I) * conj (exp (t * I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
  rw [Qubit.phaseState_val θ, inner_smul_left, inner_add_left, inner_smul_left,
    phaseState_coordinate, phaseState_coordinate]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, ofReal_add, add_mul, exp_add,
    map_mul, map_add, map_inv₀, conj_ofReal, starRingEnd_self_apply]
  have ha := he θ
  have hb := he d
  generalize exp (θ * I) = a at ha ⊢
  generalize exp (d * I) = b at hb ⊢
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹)^2 * b * (1 - conj b) * ha -
    ((Real.sqrt 2 : ℂ)⁻¹)^2 * hb

private lemma overlap_bound (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (hπ : t ≤ Real.pi)
    (hz : z = exp (t * I) * conj z) : t / Real.pi ≤ ‖z - 1‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (exp (t * I)) z 1
  have he : ‖exp (t * I) - z‖ = ‖z - 1‖ := by
    conv_lhs => rhs; rhs; rw [hz]
    rw [← show exp (t * I) * (1 - conj z) = exp (t * I) - exp (t * I) * conj z by ring,
      Complex.norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_sub_rev, ← map_one (conj : ℂ →+* ℂ),
      ← map_sub, norm_conj, map_one]
  rw [he, mul_comm (t : ℂ) I, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs] at h
  have hs := Real.mul_le_sin (show 0 ≤ t / 2 by linarith) (by linarith)
  rw [show 2 / Real.pi * (t / 2) = t / Real.pi by ring] at hs
  linarith [le_abs_self (2 * Real.sin (t / 2))]

/-- The coherent perturbation attains the linear error scale on the all-ones input.
The total angle is restricted because the distance between unitaries is bounded. -/
theorem shiftedCircuit_error_mem_Icc (δ : ℝ) (hd : 0 ≤ δ)
    (ht : rotationCount n * δ ≤ Real.pi) :
    ‖(shiftedCircuit n δ).toOperator - qftOp n‖ ∈
      Set.Icc (rotationCount n * δ / Real.pi) (rotationCount n * δ) := by
  refine ⟨?_, by simpa [abs_of_nonneg hd] using shiftedCircuit_error_le n δ⟩
  let x := fun _ : Fin n => (1 : Fin 2)
  let u := fourierState x
  let v := product ((fun i => Qubit.phaseState (outputPhase n δ i)) ∘ Fin.rev)
  let d := fun i : Fin n => ((n - 1 - i.val : ℕ) : ℝ) * δ
  have hs : ∑ i : Fin n, d i.rev = rotationCount n * δ := by
    change ∑ i, d (Fin.revPerm i) = _
    rw [Equiv.sum_comp, rotationCount, Nat.cast_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  have hz : inner ℂ u.val v.val =
      exp ((rotationCount n * δ : ℝ) * I) * conj (inner ℂ u.val v.val) := by
    let a := fun i : Fin n => (Qubit.phaseState (suffixAngle x i.rev)).val
    let b := fun i : Fin n => (Qubit.phaseState (outputPhase n δ i.rev)).val
    have hu : inner ℂ u.val v.val = ∏ i, inner ℂ (a i) (b i) :=
      inner_registerVector (fun _ => Qubit) a b
    rw [hu, ← hs, ofReal_sum, Finset.sum_mul, Complex.exp_sum, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => phase_overlap _ (d i.rev)
  have he := overlap_bound _ _ (by positivity) ht hz
  have h := norm_inner_le_norm (𝕜 := ℂ) u.val (v.val - u.val)
  rw [inner_sub_right, inner_self_eq_norm_sq_to_K, u.norm_eq_one, RCLike.ofReal_one, one_pow,
    one_mul] at h
  refine (he.trans h).trans ?_
  let A := (shiftedCircuit n δ).toOperator - qftOp n
  have hb := (LinearMap.toContinuousLinearMap A).le_opNorm (registerBasis (ZBasis 2) n x)
  rw [Operator.norm_toContinuousLinearMap, OrthonormalBasis.norm_eq_one, mul_one] at hb
  change ‖(shiftedCircuit n δ).toOperator (registerBasis (ZBasis 2) n x) -
    qftOp n (registerBasis (ZBasis 2) n x)‖ ≤ _ at hb
  unfold x at hb
  rw [qftOp_basis, allOnes] at hb
  exact hb

end FourierIteration
end QuantumProgram
