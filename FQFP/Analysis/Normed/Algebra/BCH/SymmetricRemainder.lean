/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.SymmetricSeries
public import FQFP.Analysis.Normed.Algebra.BCH.Symmetric
public import FQFP.Analysis.Normed.Algebra.BCH.TermBounds

/-!
# Symmetric BCH through degree seven

The logarithm of the symmetric exponential product has only its linear, cubic, and quintic
components through degree six. The finite coefficient identity and the analytic logarithm
tail give a seventh-order remainder with coefficient `413`. Including the septic term
cancels the error through degree eight, leaving a ninth-order bound with coefficient `1720`.

## Main results

* `norm_symmetricBchCubicTerm_le`, `norm_symmetricBchQuinticTerm_le`: polynomial bounds.
* `norm_symmetric_bch_quintic_sub_poly_le` bounds the seventh-order remainder.
* `norm_symmetricBchSepticTerm_le`: the homogeneous polynomial norm bound.
* `norm_symmetric_bch_septic_sub_poly_le` bounds the ninth-order remainder.
-/

@[expose] public noncomputable section

open NormedSpace Finset

namespace FQFP.BCH

section PolynomialBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]

/-- The symmetric cubic correction has norm at most `s³ / 12` for `s = ‖a‖ + ‖b‖`. -/
theorem norm_symmetricBchCubicTerm_le (a b : A) :
    ‖symmetricBchCubicTerm a b‖ ≤ 1 / 12 * (‖a‖ + ‖b‖) ^ 3 := by
  rw [symmetricBchCubicTerm]
  apply (norm_add_le _ _).trans
  rw [norm_neg, norm_smul, norm_smul]
  calc
    _ ≤ ‖(24 : ℚ)⁻¹‖ * (4 * ‖a‖ ^ 2 * ‖b‖) + ‖(12 : ℚ)⁻¹‖ * (4 * ‖b‖ ^ 2 * ‖a‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_double_commutator_le a b) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_double_commutator_le b a) (norm_nonneg _))
    _ = 1 / 3 * (‖a‖ / 2 + ‖b‖) * (‖a‖ * ‖b‖) := by
      norm_num [← Rat.norm_cast_real]
      ring
    _ ≤ 1 / 3 * (‖a‖ + ‖b‖) * ((‖a‖ + ‖b‖) ^ 2 / 4) := by
      gcongr
      · exact half_le_self (norm_nonneg a)
      · exact norm_mul_norm_le_sq_add_div_four a b
    _ = _ := by ring

/-- The quintic symmetric correction is bounded by the fifth power of the total input norm. -/
theorem norm_symmetricBchQuinticTerm_le (a b : A) :
    ‖symmetricBchQuinticTerm a b‖ ≤ (‖a‖ + ‖b‖) ^ 5 :=
  WordTable.norm_smul_eval_one_pair_le _ symmetricBchQuinticTermTable a b (by decide)
    symmetricBchQuinticTermTable_length (by decide +kernel)

/-- The septic symmetric correction is bounded by the seventh power of the total input norm. -/
theorem norm_symmetricBchSepticTerm_le (a b : A) :
    ‖symmetricBchSepticTerm a b‖ ≤ (‖a‖ + ‖b‖) ^ 7 :=
  WordTable.norm_smul_eval_one_pair_le _ symmetricBchSepticTermTable a b (by decide)
    symmetricBchSepticTermTable_length (by decide +kernel)

end PolynomialBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
  [CompleteSpace A]

/-- The sum of the first six nonzero logarithm coefficient norms is `49/20`.
Rounding `(49/20) * 2^6 + 2^8` up gives the coefficient `413`. -/
theorem norm_symmetric_bch_quintic_sub_poly_le (a b : A) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖symmetricBch a b - (a + b) - symmetricBchCubicTerm a b - symmetricBchQuinticTerm a b‖ ≤
      413 * (‖a‖ + ‖b‖) ^ 7 := by
  simpa only [sub_add_eq_sub_sub] using
    norm_symmetricBch_sub_le_of_sum_eq a b hab 7 (C := 413)
      (sum_logCoeff_positivePowerTrunc_eq_symmetric a b) (by norm_num [sum_range_succ])

/-- The sum of the first eight nonzero logarithm coefficient norms is `761/280`.
Rounding `(761/280) * 2^8 + 2^10` up gives the coefficient `1720`. -/
theorem norm_symmetric_bch_septic_sub_poly_le (a b : A) (hab : ‖a‖ + ‖b‖ < 1 / 4) :
    ‖symmetricBch a b - (a + b) - symmetricBchCubicTerm a b - symmetricBchQuinticTerm a b -
      symmetricBchSepticTerm a b‖ ≤ 1720 * (‖a‖ + ‖b‖) ^ 9 := by
  simpa only [sub_add_eq_sub_sub] using
    norm_symmetricBch_sub_le_of_sum_eq a b hab 9 (C := 1720)
      (sum_logCoeff_positivePowerTrunc_eq_symmetric_septic a b)
      (by norm_num [Finset.sum_range_succ])

end FQFP.BCH
