/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.TriangularSeries

/-!
# Right logarithmic derivative of a positive formal exponential

The auxiliary exponential curve identities descend through finite evaluation
to each total degree. The adjoint and exponential factors remain as blocks.
-/

@[expose] public noncomputable section

namespace FQFP

open Finset PowerSeries

variable {A : Type*} [Ring A] [Algebra ℚ A]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem evaluateTriangular_mul_exponentialCurve {p : PowerSeries (PowerSeries A)}
    (hp : Triangular p) (W : PowerSeries A) (hW : constantCoeff W = 0) :
    evaluateTriangular (p * exponentialCurve W) = evaluateTriangular p * formalExp W := by
  rw [evaluateTriangular_mul _ _ hp (triangular_exponentialCurve W hW),
    evaluateTriangular_exponentialCurve W hW]

/-- Formal exponential has the negative exponential as a right inverse. -/
theorem formalExp_mul_neg (W : PowerSeries A) (hW : constantCoeff W = 0) :
    formalExp W * formalExp (-W) = 1 := by
  rw [← evaluateTriangular_exponentialCurve W hW,
    ← evaluateTriangular_mul_exponentialCurve (triangular_exponentialCurve W hW)
      (-W) (by simp [hW]),
    exponentialCurve_mul_neg, evaluateTriangular_one]

/-- Every homogeneous coefficient of formal conjugation is a finite adjoint sum. -/
theorem coeff_formalExp_conjugate (W V : PowerSeries A) (hW : constantCoeff W = 0)
    (n : ℕ) :
    coeff n (formalExp W * V * formalExp (-W)) =
      ∑ j ∈ range (n + 1), (Nat.factorial j : ℚ)⁻¹ •
        coeff n ((LieAlgebra.ad ℚ (PowerSeries A) W ^ j) V) := by
  have hF : evaluateTriangular (exponentialCurve W * C V * exponentialCurve (-W)) =
      formalExp W * V * formalExp (-W) := by
    rw [evaluateTriangular_mul_exponentialCurve
      ((triangular_exponentialCurve W hW).mul (triangular_C V)) (-W) (by simp [hW]),
      evaluateTriangular_mul _ _ (triangular_exponentialCurve W hW) (triangular_C V),
      evaluateTriangular_C, evaluateTriangular_exponentialCurve W hW]
  rw [← hF, coeff_evaluateTriangular]
  simp only [coeff_conjugate_exponentialCurve, coeff_smul]

/-- The differential exponential identity, in every homogeneous degree over a rational algebra. -/
theorem coeff_rightLogarithmicDerivative_formalExp (D : A →ₗ[ℚ] A)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (W : PowerSeries A) (hW : constantCoeff W = 0) (n : ℕ) :
    coeff n (mapSeriesLinear D (formalExp W) * formalExp (-W)) =
      ∑ j ∈ range n, (Nat.factorial (j + 1) : ℚ)⁻¹ •
        coeff n ((LieAlgebra.ad ℚ (PowerSeries A) W ^ j) (mapSeriesLinear D W)) := by
  have hd := mapSeriesLinear_mul D hD
  rw [← evaluateTriangular_exponentialCurve W hW, ← evaluateTriangular_mapSeriesLinear,
    ← evaluateTriangular_mul_exponentialCurve ((triangular_exponentialCurve W hW).mapSeriesLinear D)
      (-W) (by simp [hW]), coeff_evaluateTriangular, sum_range_succ']
  simp only [coeff_succ_rightLogarithmicDerivative (mapSeriesLinear D) hd, coeff_smul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_rightLogarithmicDerivative _ hd,
    map_zero, add_zero]

omit [Algebra ℚ A] in
/-- Powers of a single monomial need no commutativity of the coefficient algebra. -/
theorem monomial_pow_noncomm (m : ℕ) (a : A) (j : ℕ) :
    (PowerSeries.monomial m a) ^ j = PowerSeries.monomial (m * j) (a ^ j) := by
  rw [← Polynomial.coe_monomial, ← Polynomial.coe_pow, Polynomial.monomial_pow]
  simp only [Polynomial.coe_monomial]

/-- The usual exponential curve is the formal exponential of a degree-one series. -/
theorem formalExp_monomial_one (a : A) :
    formalExp (PowerSeries.monomial 1 a) = exponentialCurve a := by
  apply PowerSeries.ext
  intro n
  have hz : constantCoeff (PowerSeries.monomial 1 a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [PowerSeries.coeff_monomial]
  simp only [formalExp, scalarSeriesApply, coeff_mk, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, one_div]
  simp only [← coeff_positiveSeries_pow]
  rw [positiveSeries_coeff _ hz]
  simp only [monomial_pow_noncomm, one_mul, PowerSeries.coeff_monomial, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  simp [coeff_exponentialCurve]

end FQFP
