/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.InnerProductSpace.TraceNormIntegral
public import FQFP.Analysis.Normed.Algebra.ExponentialConjugation
public import FQFP.CQM.Qudit.Error.UnitaryEvolution
public import FQFP.CQM.Qudit.Error.RandomUnitary

/-!
# First-order remainder of Hamiltonian conjugation

The trace-norm error after subtracting the commutator is quadratic in time.
Unitary contraction along the Taylor integral keeps the constant independent of
time, system dimension and reference dimension.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MeasureTheory NormedSpace TrotterError

namespace Qudit

noncomputable section

variable {H : Qudit}

/-- Extending a Hamiltonian rotation by the identity exponentiates the extended generator. -/
lemma tensorOneHom_hamiltonianRotation (K : selfAdjoint (Operator H)) (R : Qudit) (s : ℝ) :
    Operator.tensorOneHom H R (hamiltonianRotation K s).val =
      exp (s • Operator.tensorOneHom H R (hamiltonianGenerator K)) := by
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Operator (H ⊗ R)) := .restrictScalars ℚ ℂ _
  let T := Operator.tensorOneHom H R
  rw [hamiltonianRotation_val, map_exp T T.toAlgHom.toLinearMap.continuous_of_finiteDimensional,
    ← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- The amplified rotation acts by conjugation by the exponential of the extended generator. -/
lemma amplify_hamiltonianRotation_apply (K : selfAdjoint (Operator H)) (R : Qudit)
    (s : ℝ) (X : Operator (H ⊗ R)) :
    (QuantumChannel.ofUnitary (hamiltonianRotation K s)).toSuperoperator.amplify R X =
      expSMulConj (Operator.tensorOneHom H R (hamiltonianGenerator K)) X s := by
  let : NormedAlgebra ℚ (Operator (H ⊗ R)) := .restrictScalars ℚ ℂ _
  change (Superoperator.conjugate _).amplify R X = _
  rw [Superoperator.amplify_conjugate, tensorOneHom_hamiltonianRotation, expSMulConj,
    star_exp, StarModule.star_smul, star_trivial, ← map_star, star_hamiltonianGenerator,
    map_neg, smul_neg, neg_smul]

/-- On every input operator, the trace-norm remainder of an amplified Hamiltonian rotation
after its linear commutator term is at most `2 * s² * ‖K‖² * ‖X‖₁`. -/
theorem traceNorm_amplify_hamiltonianRotation_sub_linear_le (K : selfAdjoint (Operator H))
    (R : Qudit) (s : ℝ) (X : Operator (H ⊗ R)) :
    let B := Operator.tensorOneHom H R (hamiltonianGenerator K)
    LinearMap.traceNorm
      ((QuantumChannel.ofUnitary (hamiltonianRotation K s)).toSuperoperator.amplify R X -
        X - s • (B * X - X * B)) ≤ 2 * s ^ 2 * ‖K.val‖ ^ 2 * LinearMap.traceNorm X := by
  let B := Operator.tensorOneHom H R (hamiltonianGenerator K)
  let Y := B * (B * X - X * B) - (B * X - X * B) * B
  let f (u : ℝ) := u • expSMulConj B Y (s - u)
  let : NormedAlgebra ℚ (Operator (H ⊗ R)) := .restrictScalars ℚ ℂ _
  have ht := expSMulConj_taylor_two B X s
  rw [NormedAlgebra.ext_real (normedAlgebraReal _) (inferInstance : NormedAlgebra ℝ _)] at ht
  have hrem : expSMulConj B X s - X - s • (B * X - X * B) = ∫ u in 0..s, f u := by
    rw [ht]
    simp only [← smul_eq_mul_right, adPow, pow_two, mul_apply_eq_comp,
      LieAlgebra.ad_apply, Ring.lie_def, f, Y]
    abel
  have hf : Continuous f := by
    unfold f expSMulConj
    fun_prop
  have hint : LinearMap.traceNorm (∫ u in 0..s, f u) ≤
      |∫ u in 0..s, LinearMap.traceNorm Y * abs u| := by
    have : FiniteDimensional ℝ (Operator (H ⊗ R)) := FiniteDimensional.trans ℝ ℂ _
    apply LinearMap.traceNorm_map_intervalIntegral_le (LinearMap.id (R := ℝ))
      (hf.intervalIntegrable ..) ((continuous_const.mul continuous_abs).intervalIntegrable ..)
    intro u _
    change LinearMap.traceNorm (u • expSMulConj B Y (s - u)) ≤ LinearMap.traceNorm Y * |u|
    rw [← Complex.coe_smul, LinearMap.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm (LinearMap.traceNorm Y)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg u)
    rw [← amplify_hamiltonianRotation_apply K R]
    exact QuantumChannel.traceNorm_amplify_ofUnitary_le _ R Y
  have hβ : |∫ u in 0..s, abs u| = s ^ 2 / 2 := by
    simpa using abs_integral_abs_pow_div_factorial 2 s (by decide)
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (LinearMap.traceNorm_nonneg Y),
    hβ] at hint
  have hB : ‖B‖ ≤ ‖K.val‖ :=
    (Operator.norm_tensorOneHom_le R _).trans_eq (norm_hamiltonianGenerator K)
  have hcomm (Z : Operator (H ⊗ R)) :
      LinearMap.traceNorm (B * Z - Z * B) ≤ 2 * ‖K.val‖ * LinearMap.traceNorm Z := by
    refine (LinearMap.traceNorm_commutator_le B Z).trans ?_
    rw [Operator.norm_toContinuousLinearMap]
    exact mul_le_mul_of_nonneg_right (by gcongr) (LinearMap.traceNorm_nonneg Z)
  dsimp only
  rw [amplify_hamiltonianRotation_apply, hrem]
  calc
    _ ≤ LinearMap.traceNorm Y * (s ^ 2 / 2) := hint
    _ ≤ (2 * ‖K.val‖ * (2 * ‖K.val‖ * LinearMap.traceNorm X)) * (s ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (hcomm _).trans (mul_le_mul_of_nonneg_left (hcomm X) (by positivity))
    _ = _ := by ring

end

end Qudit
