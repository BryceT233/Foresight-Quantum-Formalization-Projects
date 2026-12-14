/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.SexticTaylor
public import FQFP.Analysis.Normed.Algebra.WordTaylor

/-!
# Taylor and mixed difference bounds for the sextic BCH polynomial

The existing sextic table supplies both the Taylor components and their weighted norm budgets.
The Taylor weights give a second-order remainder coefficient of `776/1440`.
The derivative-shift bound uses the weighted count `1836/1440`.
Independent perturbation bounds may exceed the common scale on the actual inputs.
No completeness or identity norm condition is needed.

## Main results

* `norm_bchSexticTermTaylor2Remainder_le_of_le` allows an independent perturbation bound.
* `norm_bchSexticTermTaylor2Remainder_le` gives the coefficient `776/1440` at the common scale.
* `norm_bchSexticTermLinDiffShift_le`: the derivative-shift bound.
* `norm_bchSexticTermMixedDiff_le`: the mixed difference through its Taylor constituents.
* `norm_bchSexticTerm_diff_le` gives the Lipschitz coefficient `492/1440`.
-/

@[expose] public noncomputable section

open FQFP.WordTable

namespace FQFP.BCH

variable {A : Type*} [NormedRing A]

private lemma sextic_length : ∀ p ∈ bchSexticTermTable, p.1.length = 6 := by decide

variable [NormedAlgebra ℚ A]

private lemma sextic_shift_weight :
    linDiffShiftWeight coefficientScale bchSexticTermTable 0 = (1836 / 1440 : ℝ) := by
  simp only [linDiffShiftWeight, card_wordPositions_get]
  rw [List.sum_map_norm_mul_natCast]
  have h : (bchSexticTermTable.map fun p ↦
      |(p.2 : ℚ) / coefficientScale ^ p.1.length| *
        (p.1.count 0 * (2 ^ (p.1.count 0 - 1) - 1))).sum = (1836 / 1440 : ℚ) := by
    decide +kernel
  convert congrArg (fun q : ℚ ↦ (q : ℝ)) h using 1 <;> norm_num

/-- **The two-perturbation component bound**, with coefficient `522/1440`. -/
theorem norm_bchSexticTermTaylor2Remainder2V_le_of_le (x V y : A) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) (hV : ‖V‖ ≤ Vn) :
    ‖bchSexticTermTaylor2Remainder2V x V y‖ ≤ (522 / 1440 : ℝ) * Vn ^ 2 * M ^ 4 := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    norm_taylorPiece_pair_le_of_rat coefficientScale bchSexticTermTable x V y 2 2
      (by decide) (by decide) (by decide) sextic_length hx hy hVM hV
      (522 / 1440) (by decide +kernel)

/-- **The three-perturbation component bound**, with coefficient `224/1440`. -/
theorem norm_bchSexticTermTaylor2Remainder3V_le_of_le (x V y : A) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) (hV : ‖V‖ ≤ Vn) :
    ‖bchSexticTermTaylor2Remainder3V x V y‖ ≤ (224 / 1440 : ℝ) * Vn ^ 2 * M ^ 4 := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    norm_taylorPiece_pair_le_of_rat coefficientScale bchSexticTermTable x V y 3 2
      (by decide) (by decide) (by decide) sextic_length hx hy hVM hV
      (224 / 1440) (by decide +kernel)

/-- **The four-perturbation component bound**, with coefficient `30/1440`. -/
theorem norm_bchSexticTermTaylor2Remainder4V_le_of_le (x V y : A) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) (hV : ‖V‖ ≤ Vn) :
    ‖bchSexticTermTaylor2Remainder4V x V y‖ ≤ (30 / 1440 : ℝ) * Vn ^ 2 * M ^ 4 := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    norm_taylorPiece_pair_le_of_rat coefficientScale bchSexticTermTable x V y 4 2
      (by decide) (by decide) (by decide) sextic_length hx hy hVM hV
      (30 / 1440) (by decide +kernel)

/-- Summing the Taylor weights gives `(522 + 224 + 30)/1440`.
The bound `Vn` on the perturbation may exceed the common scale `M`. -/
theorem norm_bchSexticTermTaylor2Remainder_le_of_le (x V y : A) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) (hV : ‖V‖ ≤ Vn) :
    ‖bchSexticTermTaylor2Remainder x V y‖ ≤ (776 / 1440 : ℝ) * M ^ 4 * Vn ^ 2 := by
  refine (norm_add_le_of_le
    (norm_add_le_of_le (norm_bchSexticTermTaylor2Remainder2V_le_of_le x V y M Vn hx hy hVM hV)
      (norm_bchSexticTermTaylor2Remainder3V_le_of_le x V y M Vn hx hy hVM hV))
    (norm_bchSexticTermTaylor2Remainder4V_le_of_le x V y M Vn hx hy hVM hV)).trans_eq ?_
  ring

/-- Second-order Taylor remainder at the common scale `‖x‖ + ‖V‖ + ‖y‖`. -/
theorem norm_bchSexticTermTaylor2Remainder_le (x V y : A) :
    ‖bchSexticTermTaylor2Remainder x V y‖ ≤
      (776 / 1440 : ℝ) * (‖x‖ + ‖V‖ + ‖y‖) ^ 4 * ‖V‖ ^ 2 := by
  apply norm_bchSexticTermTaylor2Remainder_le_of_le
  all_goals linarith only [norm_nonneg x, norm_nonneg V, norm_nonneg y]

/-- **Derivative-shift bound** with independent perturbation bounds.
The direction `W` is unrestricted by `M` because it occurs exactly once in each word. -/
theorem norm_bchSexticTermLinDiffShift_le_of_le (x V W y : A) (M Vn Wn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M)
    (hV : ‖V‖ ≤ Vn) (hW : ‖W‖ ≤ Wn) :
    ‖bchSexticTermLinDiffShift x V W y‖ ≤
      (1836 / 1440 : ℝ) * (Vn * Wn * M ^ 4) := by
  simpa only [sextic_shift_weight, Nat.reduceSub] using!
    norm_linDiffShift_le coefficientScale bchSexticTermTable 0 ![x, y] V W 6
      (by decide) sextic_length (fun p _ i ↦ norm_pair_le x y hx hy (p.1.get i)) hVM hV hW

/-- **Derivative-shift bound** with coefficient `1836/1440`. -/
theorem norm_bchSexticTermLinDiffShift_le (x V W y : A) :
    ‖bchSexticTermLinDiffShift x V W y‖ ≤
      (1836 / 1440 : ℝ) *
        (‖V‖ * ‖W‖ * (‖x‖ + ‖V‖ + ‖y‖) ^ 4) := by
  apply norm_bchSexticTermLinDiffShift_le_of_le
  all_goals linarith only [norm_nonneg x, norm_nonneg V, norm_nonneg y]

/-- **Mixed second-difference norm interface** through the Taylor constituents. -/
theorem norm_bchSexticTermMixedDiff_le (x V W y : A) :
    ‖bchSexticTerm (x + V + W) y - bchSexticTerm (x + V) y -
      bchSexticTerm (x + W) y + bchSexticTerm x y‖ ≤
      ‖bchSexticTermLinDiffShift x V W y‖ +
      ‖bchSexticTermTaylor2Remainder (x + V) W y‖ +
      ‖bchSexticTermTaylor2Remainder x W y‖ := by
  rw [bchSexticTermMixedDecomp]
  exact norm_sub_le_of_le (norm_add_le _ _) le_rfl

/-- Each occurrence of the first letter contributes once to the Lipschitz coefficient. -/
theorem norm_bchSexticTerm_diff_le (z x y : A) :
    ‖bchSexticTerm z y - bchSexticTerm x y‖ ≤
      (492 / 1440 : ℝ) * max ‖z‖ (max ‖x‖ ‖y‖) ^ 5 * ‖z - x‖ := by
  simpa only [bchSexticTerm, Rat.cast_div, Rat.cast_ofNat] using
    norm_eval_pair_sub_eval_pair_le_of_rat coefficientScale bchSexticTermTable z x y
      sextic_length (492 / 1440) (by decide +kernel)

end FQFP.BCH
