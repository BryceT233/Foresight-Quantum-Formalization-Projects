/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

import FQFP

/-!
# Published binary Suzuki prefactor

Check the public API against the eight terms of Childs et al., Appendix J,
Proposition J.1, in their displayed order.
-/

open FQFP.BCH NormedSpace
open scoped RealScalar

attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
  [StarRing A] [CStarRing A] [StarModule ℝ A]

example (a b : A) (ha : star a = -a) (hb : star b = -b) (h : ℝ) :
    ‖fiveStageStrangProduct a b suzukiP h - exp (h • (a + b))‖ ≤ |h| ^ 5 *
      (0.0047 * ‖⁅a, ⁅a, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 0.0057 * ‖⁅a, ⁅a, ⁅b, ⁅b, a⁆⁆⁆⁆‖ +
       0.0046 * ‖⁅a, ⁅b, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 0.0074 * ‖⁅a, ⁅b, ⁅b, ⁅b, a⁆⁆⁆⁆‖ +
       0.0097 * ‖⁅b, ⁅a, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 0.0097 * ‖⁅b, ⁅a, ⁅b, ⁅b, a⁆⁆⁆⁆‖ +
       0.0173 * ‖⁅b, ⁅b, ⁅a, ⁅b, a⁆⁆⁆⁆‖ + 0.0284 * ‖⁅b, ⁅b, ⁅b, ⁅b, a⁆⁆⁆⁆‖) := by
  simpa [Fin.sum_univ_succ, suzukiFourthOrderCommutatorBoundWeight, add_assoc] using
    norm_suzukiProduct_sub_exp_le_weighted_of_skewAdjoint a b ha hb h

#print axioms FQFP.BCH.norm_suzukiProduct_sub_exp_le_weighted_of_skewAdjoint

