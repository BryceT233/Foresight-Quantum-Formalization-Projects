/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.Terms
public import FQFP.Analysis.Normed.Algebra.BCH.Truncation
import FQFP.Algebra.Lie.BCH.Compatibility.LowDegree

/-!
# Order-5 BCH remainder

The homogeneous truncation through degree 4 has error at most
`35 s^5 / (2 - exp s)` for `s = ‖a‖ + ‖b‖ < log 2`.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP.BCH

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
  [CompleteSpace 𝔸]

/-- The order-5 BCH remainder has coefficient `35` throughout the convergence ball. -/
theorem norm_bch_quintic_remainder_le (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖bch a b - (a + b) - (2 : ℚ)⁻¹ • (a * b - b * a) -
      bchCubicTerm a b - bchQuarticTerm a b‖ ≤
      35 * (‖a‖ + ‖b‖) ^ 5 / (2 - Real.exp (‖a‖ + ‖b‖)) := by
  simpa only [← bch_quartic_truncation_eq_sum_positivePowerTrunc a b, sub_add_eq_sub_sub] using
    norm_bch_sub_sum_positivePowerTrunc_le a b 5 (K := 35) hab (by norm_num [sum_range_succ])

end FQFP.BCH
