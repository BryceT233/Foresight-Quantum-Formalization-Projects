/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.Associative.QuinticTaylor
public import FQFP.Analysis.Normed.Algebra.WordTaylor

/-!
# Difference and Taylor bounds for the quintic BCH term

The first-order Lipschitz estimates for the homogeneous quintic BCH polynomial count
occurrences in four groups of binary words. The Taylor remainder uses weighted substitution
counts from the quintic coefficient table and the decomposition in
`FQFP.Algebra.Lie.BCH.Associative.QuinticTaylor`.

## Main results

* `norm_bchQuinticGroup1_diff_le` and the other three group estimates.
* `norm_bchQuinticTerm_diff_le` gives the Lipschitz coefficient `440/720`.
* `norm_bchQuinticTermTaylor2Remainder2V_le` and its `3V` and `4V` counterparts.
* `norm_bchQuinticTermTaylor2Remainder_le_of_le` allows an independent perturbation bound.
* `norm_bchQuinticTermTaylor2Remainder_le` gives the coefficient `536/720` at the common scale.

The norm estimates use positive-length products and require no normalization of the norm
of the identity. The weighted counts for two, three and four substitutions give the coefficients
`384/720`, `136/720` and `16/720`, respectively.
-/

@[expose] public noncomputable section

open FQFP.WordTable

namespace FQFP.BCH

/-- **The bracket bound**: the four groups at their coefficients `-1`, `4`, `-6`, `24`. -/
lemma norm_bchQuinticBracket_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    (v1 v4 v6 v24 : 𝔸) :
    ‖bchQuinticBracket v1 v4 v6 v24‖ ≤ ‖v1‖ + 4 * ‖v4‖ + 6 * ‖v6‖ + 24 * ‖v24‖ := by
  have h := norm_add_le_of_le
    (norm_sub_le_of_le (norm_add_le (-v1) ((4 : ℚ) • v4)) (le_refl ‖(6 : ℚ) • v6‖))
    (le_refl ‖(24 : ℚ) • v24‖)
  simpa only [bchQuinticBracket, norm_neg, norm_smul, ← Rat.norm_cast_real, Rat.cast_ofNat,
    Real.norm_ofNat] using h

/-- Combine the four group estimates at their BCH coefficients, including the factor `1/720`. -/
lemma norm_inv_smul_bchQuinticBracket_le_of_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    {v1 v4 v6 v24 : A} {n1 n4 n6 n24 R : ℝ}
    (h1 : ‖v1‖ ≤ n1 * R) (h4 : ‖v4‖ ≤ n4 * R) (h6 : ‖v6‖ ≤ n6 * R)
    (h24 : ‖v24‖ ≤ n24 * R) :
    ‖(720 : ℚ)⁻¹ • bchQuinticBracket v1 v4 v6 v24‖ ≤
      ((n1 + 4 * n4 + 6 * n6 + 24 * n24) / 720) * R := by
  have h := norm_bchQuinticBracket_le v1 v4 v6 v24
  rw [norm_smul, norm_inv, ← Rat.norm_cast_real]
  norm_num only [Rat.cast_ofNat, Real.norm_ofNat]
  linarith only [h, h1, h4, h6, h24]

/-- The Lipschitz constant of a quintic word group counts its `a`-positions. -/
private lemma norm_quintic_group_diff_le {𝔸 : Type*} [NormedRing 𝔸] {m : ℕ}
    (words : Fin m → Fin 5 → Fin 2) (N : ℕ)
    (hN : (∑ i, (Finset.univ.filter fun j ↦ words i j = 0).card) = N)
    (z x y : 𝔸) :
    ‖∑ i, ((List.ofFn (words i)).map ![z, y]).prod -
      ∑ i, ((List.ofFn (words i)).map ![x, y]).prod‖ ≤
      N * (‖z‖ + ‖x‖ + ‖y‖) ^ 4 * ‖z - x‖ := by
  have hz : ‖z‖ ≤ ‖z‖ + ‖x‖ + ‖y‖ := by
    linarith [norm_nonneg x, norm_nonneg y]
  have hx : ‖x‖ ≤ ‖z‖ + ‖x‖ + ‖y‖ := by
    linarith [norm_nonneg z, norm_nonneg y]
  have hy : ‖y‖ ≤ ‖z‖ + ‖x‖ + ‖y‖ := by
    linarith [norm_nonneg z, norm_nonneg x]
  simpa only [List.map_ofFn, Function.comp_def, ← Nat.cast_sum, hN] using
    norm_sum_binWord_diff_le words z x y hz hx hy

section Groups

variable {𝔸 : Type*} [NormedRing 𝔸]

/-! ### The four groups -/

/-- **Lipschitz bound for `bchQuinticGroup1` in its first argument**:
`‖G₁(z,y) - G₁(x,y)‖ ≤ 10 M⁴ ‖z - x‖` with `M = ‖z‖ + ‖x‖ + ‖y‖`. -/
theorem norm_bchQuinticGroup1_diff_le (z x y : 𝔸) :
    ‖bchQuinticGroup1 z y - bchQuinticGroup1 x y‖ ≤ 10 * (‖z‖ + ‖x‖ + ‖y‖) ^ 4 * ‖z - x‖ :=
  norm_quintic_group_diff_le bchQuinticGroup1Words 10
    (by decide) z x y

/-- **Lipschitz bound for `bchQuinticGroup4` in its first argument**: `≤ 25 M⁴ ‖z - x‖`. -/
theorem norm_bchQuinticGroup4_diff_le (z x y : 𝔸) :
    ‖bchQuinticGroup4 z y - bchQuinticGroup4 x y‖ ≤ 25 * (‖z‖ + ‖x‖ + ‖y‖) ^ 4 * ‖z - x‖ :=
  norm_quintic_group_diff_le bchQuinticGroup4Words 25
    (by decide) z x y

/-- **Lipschitz bound for `bchQuinticGroup6` in its first argument**: `≤ 35 M⁴ ‖z - x‖`. -/
theorem norm_bchQuinticGroup6_diff_le (z x y : 𝔸) :
    ‖bchQuinticGroup6 z y - bchQuinticGroup6 x y‖ ≤ 35 * (‖z‖ + ‖x‖ + ‖y‖) ^ 4 * ‖z - x‖ :=
  norm_quintic_group_diff_le bchQuinticGroup6Words 35
    (by decide) z x y

/-- **Lipschitz bound for `bchQuinticGroup24` in its first argument**: `≤ 5 M⁴ ‖z - x‖`. -/
theorem norm_bchQuinticGroup24_diff_le (z x y : 𝔸) :
    ‖bchQuinticGroup24 z y - bchQuinticGroup24 x y‖ ≤ 5 * (‖z‖ + ‖x‖ + ‖y‖) ^ 4 * ‖z - x‖ :=
  norm_quintic_group_diff_le bchQuinticGroup24Words 5
    (by decide) z x y

end Groups

section Term

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

private lemma quintic_length : ∀ p ∈ bchQuinticTermTable, p.1.length = 5 := by decide +kernel

/-- Each occurrence of the first letter contributes once to the Lipschitz coefficient. -/
theorem norm_bchQuinticTerm_diff_le (z x y : 𝔸) :
    ‖bchQuinticTerm z y - bchQuinticTerm x y‖ ≤
      (440 / 720 : ℝ) * max ‖z‖ (max ‖x‖ ‖y‖) ^ 4 * ‖z - x‖ := by
  simpa only [eval_bchQuinticTermTable, Rat.cast_div, Rat.cast_ofNat] using
    norm_eval_pair_sub_eval_pair_le_of_rat coefficientScale bchQuinticTermTable z x y
      quintic_length (440 / 720) (by decide +kernel)

end Term

/-! ### Taylor component bounds -/

/-- Numerators of the bounds for the components with two, three and four perturbations. -/
private def quinticRemainderNumerator : Fin 3 → ℕ := ![384, 136, 16]

private lemma norm_quinticSubsetPiece_le_of_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    (i : Fin 3) (x V y : A) {M Vn : ℝ}
    (hx : ‖x‖ ≤ M) (hV : ‖V‖ ≤ Vn) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) :
    ‖bchQuinticSubsetPiece (i + 2 : ℕ) x V y‖ ≤
      (quinticRemainderNumerator i : ℝ) / 720 * Vn ^ 2 * M ^ 3 := by
  rw [bchQuinticSubsetPiece_eq_taylorPiece]
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.reduceSub] using
    norm_taylorPiece_pair_le_of_rat coefficientScale bchQuinticTermTable x V y (i + 2) 2
      (by decide) (by lia) (by lia) quintic_length hx hy hVM hV
      (quinticRemainderNumerator i / 720) (by fin_cases i <;> decide +kernel)

private lemma norm_quinticSubsetPiece_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    (i : Fin 3) (x V y : A) :
    ‖bchQuinticSubsetPiece (i + 2 : ℕ) x V y‖ ≤
      (quinticRemainderNumerator i : ℝ) / 720 * ((‖x‖ + ‖V‖ + ‖y‖) ^ 3 * ‖V‖ ^ 2) := by
  rw [mul_comm (_ ^ 3), ← mul_assoc]
  apply norm_quinticSubsetPiece_le_of_le
  all_goals linarith only [norm_nonneg x, norm_nonneg V, norm_nonneg y]

/-- Bound for the `2V` piece at independent bounds for the base and perturbation.
Only the actual perturbation norm, not its bound `Vn`, must be bounded by `M`. -/
theorem norm_bchQuinticTermTaylor2Remainder2V_le_of_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hV : ‖V‖ ≤ Vn) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) :
    ‖bchQuinticTermTaylor2Remainder2V x V y‖ ≤ (384 / 720 : ℝ) * Vn ^ 2 * M ^ 3 :=
  norm_quinticSubsetPiece_le_of_le 0 x V y hx hV hy hVM

/-- The `2V` bound with the common scale `‖x‖ + ‖V‖ + ‖y‖`. -/
theorem norm_bchQuinticTermTaylor2Remainder2V_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) :
    ‖bchQuinticTermTaylor2Remainder2V x V y‖
      ≤ (384 / 720 : ℝ) * ((‖x‖ + ‖V‖ + ‖y‖) ^ 3 * ‖V‖ ^ 2) :=
  norm_quinticSubsetPiece_le 0 x V y

/-- Bound for the `3V` piece at independent bounds for the base and perturbation.
Only the actual perturbation norm, not its bound `Vn`, must be bounded by `M`. -/
theorem norm_bchQuinticTermTaylor2Remainder3V_le_of_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hV : ‖V‖ ≤ Vn) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) :
    ‖bchQuinticTermTaylor2Remainder3V x V y‖ ≤ (136 / 720 : ℝ) * Vn ^ 2 * M ^ 3 :=
  norm_quinticSubsetPiece_le_of_le 1 x V y hx hV hy hVM

/-- The `3V` bound with the common scale `‖x‖ + ‖V‖ + ‖y‖`. -/
theorem norm_bchQuinticTermTaylor2Remainder3V_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) :
    ‖bchQuinticTermTaylor2Remainder3V x V y‖
      ≤ (136 / 720 : ℝ) * ((‖x‖ + ‖V‖ + ‖y‖) ^ 3 * ‖V‖ ^ 2) :=
  norm_quinticSubsetPiece_le 1 x V y

/-- Bound for the `4V` piece at independent bounds for the base and perturbation.
Only the actual perturbation norm, not its bound `Vn`, must be bounded by `M`. -/
theorem norm_bchQuinticTermTaylor2Remainder4V_le_of_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hV : ‖V‖ ≤ Vn) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) :
    ‖bchQuinticTermTaylor2Remainder4V x V y‖ ≤ (16 / 720 : ℝ) * Vn ^ 2 * M ^ 3 :=
  norm_quinticSubsetPiece_le_of_le 2 x V y hx hV hy hVM

/-- The `4V` bound with the common scale `‖x‖ + ‖V‖ + ‖y‖`. -/
theorem norm_bchQuinticTermTaylor2Remainder4V_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) :
    ‖bchQuinticTermTaylor2Remainder4V x V y‖
      ≤ (16 / 720 : ℝ) * ((‖x‖ + ‖V‖ + ‖y‖) ^ 3 * ‖V‖ ^ 2) :=
  norm_quinticSubsetPiece_le 2 x V y

/-- Summing the three Taylor weights gives `(384 + 136 + 16)/720`.
The bound `Vn` on the perturbation may exceed the common scale `M`. -/
theorem norm_bchQuinticTermTaylor2Remainder_le_of_le {A : Type*}
    [NormedRing A] [NormedAlgebra ℚ A] (x V y : A) (M Vn : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hVM : ‖V‖ ≤ M) (hV : ‖V‖ ≤ Vn) :
    ‖bchQuinticTermTaylor2Remainder x V y‖ ≤ (536 / 720 : ℝ) * M ^ 3 * Vn ^ 2 := by
  refine (norm_add_le_of_le
    (norm_add_le_of_le (norm_bchQuinticTermTaylor2Remainder2V_le_of_le x V y M Vn hx hV hy hVM)
      (norm_bchQuinticTermTaylor2Remainder3V_le_of_le x V y M Vn hx hV hy hVM))
    (norm_bchQuinticTermTaylor2Remainder4V_le_of_le x V y M Vn hx hV hy hVM)).trans_eq ?_
  ring

/-- Second-order Taylor remainder at the common scale `‖x‖ + ‖V‖ + ‖y‖`. -/
theorem norm_bchQuinticTermTaylor2Remainder_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] (x V y : 𝔸) :
    ‖bchQuinticTermTaylor2Remainder x V y‖ ≤
      (536 / 720 : ℝ) * (‖x‖ + ‖V‖ + ‖y‖) ^ 3 * ‖V‖ ^ 2 := by
  apply norm_bchQuinticTermTaylor2Remainder_le_of_le
  all_goals linarith only [norm_nonneg x, norm_nonneg V, norm_nonneg y]

end FQFP.BCH
