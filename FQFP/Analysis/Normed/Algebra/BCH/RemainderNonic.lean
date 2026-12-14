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
# Order-9 BCH remainder

The homogeneous truncation through degree 8 has error at most
`697 s^9 / (2 - exp s)` for `s = ‖a‖ + ‖b‖ < log 2`.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP.BCH

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
  [CompleteSpace A]

/-- The order-9 BCH remainder has coefficient `697` throughout the convergence ball. -/
theorem norm_bch_nonic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a) - bchCubicTerm a b -
      bchQuarticTerm a b - bchQuinticTerm a b - bchSexticTerm a b -
      bchSepticTerm a b - bchOcticTerm a b‖ ≤
      697 * (‖a‖ + ‖b‖) ^ 9 / (2 - Real.exp (‖a‖ + ‖b‖)) := by
  simpa only [← bch_octic_truncation_eq a b, sub_add_eq_sub_sub] using
    norm_bch_sub_sum_positivePowerTrunc_le a b 9 (K := 697) hab (by norm_num [sum_range_succ])

end FQFP.BCH
