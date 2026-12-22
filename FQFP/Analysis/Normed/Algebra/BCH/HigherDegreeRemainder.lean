/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.Terms
public import FQFP.Analysis.Normed.Algebra.BCH.Truncation
import FQFP.Algebra.Lie.BCH.Associative.Truncation

/-!
# BCH remainders of orders six through nine

For `s = ‖a‖ + ‖b‖ < log 2`, the error after truncation through degree `n - 1` is at most
`K * s ^ n / (2 - exp s)`. The respective constants are 75, 158, 333 and 697.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP.BCH

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
  [CompleteSpace A]

/-- The order-6 BCH remainder has coefficient `75` throughout the convergence ball. -/
theorem norm_bch_sextic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a) -
      bchCubicTerm a b - bchQuarticTerm a b - bchQuinticTerm a b‖ ≤
      75 * (‖a‖ + ‖b‖) ^ 6 / (2 - Real.exp (‖a‖ + ‖b‖)) := by
  simpa only [← bch_quintic_truncation_eq_sum_positivePowerTrunc a b, sub_add_eq_sub_sub] using
    norm_bch_sub_sum_positivePowerTrunc_le a b 6 (K := 75) hab (by norm_num [sum_range_succ])

/-- The order-7 BCH remainder has coefficient `158` throughout the convergence ball. -/
theorem norm_bch_septic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a) -
      bchCubicTerm a b - bchQuarticTerm a b - bchQuinticTerm a b - bchSexticTerm a b‖ ≤
      158 * (‖a‖ + ‖b‖) ^ 7 / (2 - Real.exp (‖a‖ + ‖b‖)) := by
  simpa only [← bch_sextic_truncation_eq a b, sub_add_eq_sub_sub] using
    norm_bch_sub_sum_positivePowerTrunc_le a b 7 (K := 158) hab (by norm_num [sum_range_succ])

/-- The order-8 BCH remainder has coefficient `333` throughout the convergence ball. -/
theorem norm_bch_octic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a) - bchCubicTerm a b -
      bchQuarticTerm a b - bchQuinticTerm a b - bchSexticTerm a b - bchSepticTerm a b‖ ≤
      333 * (‖a‖ + ‖b‖) ^ 8 / (2 - Real.exp (‖a‖ + ‖b‖)) := by
  simpa only [← bch_septic_truncation_eq a b, sub_add_eq_sub_sub] using
    norm_bch_sub_sum_positivePowerTrunc_le a b 8 (K := 333) hab (by norm_num [sum_range_succ])

/-- The order-9 BCH remainder has coefficient `697` throughout the convergence ball. -/
theorem norm_bch_nonic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a) - bchCubicTerm a b -
      bchQuarticTerm a b - bchQuinticTerm a b - bchSexticTerm a b -
      bchSepticTerm a b - bchOcticTerm a b‖ ≤
      697 * (‖a‖ + ‖b‖) ^ 9 / (2 - Real.exp (‖a‖ + ‖b‖)) := by
  simpa only [← bch_octic_truncation_eq a b, sub_add_eq_sub_sub] using
    norm_bch_sub_sum_positivePowerTrunc_le a b 9 (K := 697) hab (by norm_num [sum_range_succ])

end FQFP.BCH
