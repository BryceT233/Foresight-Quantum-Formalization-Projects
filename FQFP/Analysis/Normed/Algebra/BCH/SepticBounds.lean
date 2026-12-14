/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.SepticTaylor
public import FQFP.Analysis.Normed.Algebra.WordTaylor

/-!
# Taylor bounds for the septic BCH polynomial

The existing septic coefficient table supplies the same substitution pieces used in its
algebraic expansion. Their absolute coefficient budgets control the second-order remainder
and the first-argument Lipschitz estimate. The corresponding coefficients are
`29760/30240` and `10416/30240`, respectively.

## Main results

* `norm_bchSepticTermTaylor2Remainder_le_of_le` allows an independent perturbation bound.
* `norm_bchSepticTermTaylor2Remainder_le` gives the coefficient `29760/30240` at the common scale.
* `norm_bchSepticTerm_diff_le` gives the Lipschitz coefficient `10416/30240`.

The independent perturbation bound need not lie below the common scale on actual input norms.
No completeness, identity norm, or smallness condition is required.
-/

@[expose] public noncomputable section

open FQFP.WordTable

namespace FQFP.BCH

private lemma septic_length : ∀ p ∈ bchSepticTermTable, p.1.length = 7 := by
  have hall : bchSepticTermTable.all (fun p ↦ decide (p.1.length = 7)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]

/-- Summing the Taylor weights gives `(14568 + 10380 + 3968 + 780 + 64)/30240`.
The bound `Vn` on the perturbation may exceed the common scale `M`. -/
theorem norm_bchSepticTermTaylor2Remainder_le_of_le (x V y : A) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) (hV : ‖V‖ ≤ Vn) :
    ‖bchSepticTermTaylor2Remainder x V y‖ ≤
      (29760 / 30240 : ℝ) * M ^ 5 * Vn ^ 2 := by
  simpa [bchSepticTermTaylor2Remainder, bchSepticSubsetPiece] using
    norm_sum_taylorPiece_pair_le coefficientScale bchSepticTermTable x V y 6 2
      (by decide) (by decide) septic_length hx hy hVM hV
      (sum_taylorWeight_le_of_rat _ _ _ _ _ (29760 / 30240) (by decide +kernel))

/-- Second-order Taylor remainder at the common scale `‖x‖ + ‖V‖ + ‖y‖`. -/
theorem norm_bchSepticTermTaylor2Remainder_le (x V y : A) :
    ‖bchSepticTermTaylor2Remainder x V y‖ ≤
      (29760 / 30240 : ℝ) * (‖x‖ + ‖V‖ + ‖y‖) ^ 5 * ‖V‖ ^ 2 := by
  apply norm_bchSepticTermTaylor2Remainder_le_of_le
  all_goals linarith only [norm_nonneg x, norm_nonneg V, norm_nonneg y]

/-- Each occurrence of the first letter contributes once to the Lipschitz coefficient. -/
theorem norm_bchSepticTerm_diff_le (z x y : A) :
    ‖bchSepticTerm z y - bchSepticTerm x y‖ ≤
      (10416 / 30240 : ℝ) * max ‖z‖ (max ‖x‖ ‖y‖) ^ 6 * ‖z - x‖ := by
  simpa only [bchSepticTerm, Rat.cast_div, Rat.cast_ofNat] using
    norm_eval_pair_sub_eval_pair_le_of_rat coefficientScale bchSepticTermTable z x y
      septic_length (10416 / 30240) (by decide +kernel)

end FQFP.BCH
