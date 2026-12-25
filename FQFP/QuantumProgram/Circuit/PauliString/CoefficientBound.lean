/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PauliCoefficientOpNorm.lean, Observable.sum_abs_pauliCoeff_le.
AxQM/Concrete/PauliCoefficientBound.lean, sq_sum_abs_pauliCoeff_le.
Here sum_abs_coeff_le uses the register trace of the square and FQFP's ordered terms.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.PauliString.Decomposition
import Mathlib.Algebra.Order.Chebyshev

/-! # Pauli coefficient bounds for Nielsen and Chuang, Problem 4.3(6) -/

public section

open CategoryTheory Qudit Qudit.PauliString

namespace QuantumProgram.PauliString

variable {n : ℕ}

/-- A Pauli word has operator norm at most one, also on the empty register. -/
theorem norm_toOperator_le_one (g : Fin n → Fin 4) : ‖toOperator g‖ ≤ 1 := by
  rw [← siteProduct_active]
  generalize active g = l
  induction l with
  | nil => exact Operator.norm_unitary_le_one (1 : unitary (Operator (RegisterSpace n)))
  | cons i l ih =>
    rw [siteProduct]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ih)
    have hu : DaggerCategory.IsUnitary (matrixToEnd (pauli (g i))).asHom := by
      generalize g i = m
      fin_cases m
      · rw [isUnitary_matrixToEnd_iff]
        simp [pauli]
      · exact Qubit.isUnitary_pauliX
      · exact Qubit.isUnitary_pauliY
      · exact Qubit.isUnitary_pauliZ
    have he (A : End Qubit) : StraightLine.singleSiteLift (fun _ => Qubit) (wire i) A =
        (Register.site (fun _ : Fin n => Qubit) i).liftOperator A.asHom.hom :=
      orderedLift_site (fun _ => Qubit) (wire i) 0 A.asHom.hom
    rw [he]
    exact (LIOfIsIsometry (UnitaryProgram.liftGateHom
      (Register.site (fun _ : Fin n => Qubit) i).liftOperator
      (matrixToEnd (pauli (g i))).asHom).denoteHom).norm_toContinuousLinearMap_le

private theorem trace_square (a : (Fin n → Fin 4) → ℝ)
    (A : Operator (RegisterSpace n)) (ha : ∑ i, (terms a i).val = A) :
    (A * A).trace.re = (∑ g, a g ^ 2) * 2 ^ n := by
  let b := (registerBasis (ZBasis 2) n).toBasis
  have he : LinearMap.toMatrix b b A = ∑ g, (a g : ℂ) • pauliString g := by
    have hh : ∑ g, (a g : ℂ) • toOperator g = A :=
      ((words n).sum_comp (fun g => (a g : ℂ) • toOperator g)).symm.trans ha
    rw [← hh, map_sum]
    simp only [map_smul, toOperator, b, LinearMap.toMatrix_toLin]
  rw [Operator.trace, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, he,
    Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, pauliString_trace_mul_sum_smul, smul_eq_mul,
    ← mul_assoc, ← sq]
  norm_cast

/-- A weighted Pauli term is bounded in norm by the absolute coefficient. -/
theorem norm_term_le (g : Fin n → Fin 4) (c : ℝ) : ‖(term g c).val‖ ≤ |c| := by
  change ‖(c : ℂ) • toOperator g‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_toOperator_le_one _)

/-- The squared coefficients sum to at most the squared operator norm. -/
theorem sum_sq_coeff_le (a : (Fin n → Fin 4) → ℝ)
    (A : Operator (RegisterSpace n)) (ha : ∑ i, (terms a i).val = A) :
    ∑ g, a g ^ 2 ≤ ‖A‖ ^ 2 := by
  let b := registerBasis (ZBasis 2) n
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ n by positivity)
  rw [← trace_square a A ha, ← Operator.trace_toMatrix b, Matrix.trace, Complex.re_sum]
  calc
    _ ≤ ∑ _ : Fin n → Fin 2, ‖A‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrixOrthonormal_apply_apply]
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [OrthonormalBasis.norm_eq_one, one_mul]
      have h := (LinearMap.toContinuousLinearMap (A * A)).le_opNorm (b i)
      rw [Operator.norm_toContinuousLinearMap, OrthonormalBasis.norm_eq_one, mul_one] at h
      exact h.trans ((norm_mul_le A A).trans_eq (sq _).symm)
    _ = _ := by simp [mul_comm]

/-- The coefficient ℓ¹ norm is bounded by the register dimension times the operator norm. -/
theorem sum_abs_coeff_le (a : (Fin n → Fin 4) → ℝ)
    (A : Operator (RegisterSpace n)) (ha : ∑ i, (terms a i).val = A) :
    ∑ g, |a g| ≤ 2 ^ n * ‖A‖ := by
  have hb := sum_sq_coeff_le a A ha
  apply le_of_sq_le_sq _ (by positivity)
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun g => |a g|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at hc
  rw [mul_pow, pow_right_comm (2 : ℝ) n 2]
  norm_num
  exact hc.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end QuantumProgram.PauliString
