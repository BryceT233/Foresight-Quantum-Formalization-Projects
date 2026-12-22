/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.BCH.Commutator
public import FQFP.Analysis.Normed.Algebra.BCH.HigherDegreeRemainder
import FQFP.Analysis.Normed.Algebra.BCH.TermBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Input and denominator control for nested BCH compositions

If `2 ‖x‖ + ‖y‖ ≤ s ≤ 1/4`, the inner pair `x, y` is inside the BCH convergence range,
and the outer pair `bch x y, x` has total norm at most `17s/16`. The logarithm denominators
are bounded below by `5/7` at the inner scale and by `11/16` at the outer scale.
Taking `x = a/2`, `y = b` gives the input control shared by symmetric BCH estimates.

## Main results

* `norm_half_smul_le`, `norm_half_commutator_le`: half-scaled norm estimates.
* `norm_bch_septic_remainder_le_of_le`: recover the seventh-order error from the ninth.
* `norm_bch_sub_add_sub_bracket_le_of_le_quarter`: cubic bound on the smaller ball.
* `norm_bch_add_norm_le_of_le_quarter`: norm control for a nested BCH input.
* `norm_bch_add_norm_lt_log_two`: convergence of the outer BCH pair.
-/

@[expose] public noncomputable section

namespace FQFP.BCH

/-! ### Scalar denominator estimates -/

/-- A radius bound `r ≤ c * s` and a denominator bound `0 < d ≤ D` give
a remainder coefficient `M` whenever `K * c ^ n ≤ M * d`. -/
lemma mul_pow_div_le_mul_pow {K M r s c d D : ℝ} (n : ℕ)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hs : 0 ≤ s) (hradius : r ≤ c * s)
    (hd : 0 < d) (hden : d ≤ D) (hbudget : K * c ^ n ≤ M * d) :
    K * r ^ n / D ≤ M * s ^ n := by
  calc
    _ ≤ K * (c * s) ^ n / d :=
      div_le_div₀ (mul_nonneg hK (pow_nonneg (hr.trans hradius) n))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hradius n) hK) hd hden
    _ = (K * c ^ n / d) * s ^ n := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr hbudget) (pow_nonneg hs n)

private lemma le_two_sub_exp_of_le {t r d : ℝ} (ht : t ≤ r) (hr : 0 ≤ r) (hr1 : r < 1)
    (hd : d ≤ 1 - r - r ^ 2 / 2 - r ^ 3 / (6 * (1 - r))) : d ≤ 2 - Real.exp t := by
  linarith only [hd, Real.exp_le_exp.mpr ht, real_exp_third_order_le_div hr hr1]

/-- A lower bound on the inner logarithm denominator. -/
lemma five_sevenths_le_two_sub_exp {t : ℝ} (ht : t ≤ 1 / 4) :
    (5 : ℝ) / 7 ≤ 2 - Real.exp t :=
  le_two_sub_exp_of_le ht (by norm_num) (by norm_num) (by norm_num)

/-- A lower bound on the outer logarithm denominator. -/
lemma eleven_sixteenths_le_two_sub_exp {t : ℝ} (ht : t ≤ 17 / 64) :
    (11 : ℝ) / 16 ≤ 2 - Real.exp t :=
  le_two_sub_exp_of_le ht (by norm_num) (by norm_num) (by norm_num)

/-- The scale `1/2` lies inside the sufficient logarithm convergence radius. -/
lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

/-- Restore a degree-`n` term after bounding the next remainder on a ball of radius `r`. -/
private lemma norm_le_of_sub_le_mul_pow {E : Type*} [SeminormedAddGroup E]
    {u v : E} {s r C K M : ℝ} (n : ℕ) (hs : 0 ≤ s) (hr : s ≤ r)
    (hu : ‖u - v‖ ≤ C * s ^ (n + 1)) (hv : ‖v‖ ≤ K * s ^ n)
    (hC : 0 ≤ C) (hM : C * r + K ≤ M) : ‖u‖ ≤ M * s ^ n := by
  refine (norm_le_norm_sub_add u v).trans ((add_le_add hu hv).trans ?_)
  rw [pow_succ', ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add_left (mul_le_mul_of_nonneg_left hr hC) K).trans hM) (pow_nonneg hs n)

/-! ### Norm control for two consecutive BCH applications -/

section Norm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]

/-- Multiplication by the rational half contracts the norm by at least a factor of two. -/
lemma norm_half_smul_le (a : A) : ‖(2 : ℚ)⁻¹ • a‖ ≤ ‖a‖ / 2 := by
  calc
    _ ≤ ‖(2 : ℚ)⁻¹‖ * ‖a‖ := norm_smul_le _ _
    _ = ‖a‖ / 2 := by norm_num [← Rat.norm_cast_real, div_eq_mul_inv, mul_comm]

/-- A half-scaled first input satisfies the weighted bound for nested BCH. -/
lemma two_mul_norm_half_smul_add_norm_le (a b : A) :
    2 * ‖(2 : ℚ)⁻¹ • a‖ + ‖b‖ ≤ ‖a‖ + ‖b‖ := by
  have h := norm_half_smul_le a
  linarith only [h]

/-- The half-scaled commutator is bounded by the product of the two input norms. -/
lemma norm_half_commutator_le (x y : A) :
    ‖(2 : ℚ)⁻¹ • (x * y - y * x)‖ ≤ ‖x‖ * ‖y‖ := by
  simpa [TrotterError.nestedCommOfList, Ring.lie_def, mul_comm] using
    norm_smul_nestedCommOfList_le_of_le_one y [x] (c := (2 : ℚ)⁻¹)
      (by norm_num [← Rat.norm_cast_real])

variable [CompleteSpace A]

/-- Recover a seventh-order estimate by restoring the octic and septic terms.
Each step multiplies the preceding coefficient by the radius and adds the term bound. -/
lemma norm_bch_septic_remainder_le_of_le (x y : A) {r d K : ℝ}
    (hr : ‖x‖ + ‖y‖ ≤ r) (hd : 0 < d) (hden : d ≤ 2 - Real.exp (‖x‖ + ‖y‖))
    (hK : (697 / d * r + 1) * r + 1 ≤ K) :
    ‖bch x y - (x + y) - (2 : ℚ)⁻¹ • (x * y - y * x) - bchCubicTerm x y -
      bchQuarticTerm x y - bchQuinticTerm x y - bchSexticTerm x y‖ ≤
      K * (‖x‖ + ‖y‖) ^ 7 := by
  have ht := add_nonneg (norm_nonneg x) (norm_nonneg y)
  have hr0 := ht.trans hr
  have hconv : ‖x‖ + ‖y‖ < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mpr (sub_pos.mp (hd.trans_le hden))
  have h₉ := (norm_bch_nonic_remainder_le x y hconv).trans
    (div_le_div_of_nonneg_left (by positivity) hd hden)
  rw [← div_mul_eq_mul_div] at h₉
  have h₈ := norm_le_of_sub_le_mul_pow 8 ht hr h₉
    (K := 1) (by simpa only [one_mul] using norm_bchOcticTerm_le x y) (by positivity) le_rfl
  exact norm_le_of_sub_le_mul_pow 7 ht hr h₈
    (K := 1) (by simpa only [one_mul] using norm_bchSepticTerm_le x y) (by positivity) hK

/-- The seventh-order estimate on the closed quarter ball. -/
lemma norm_bch_septic_remainder_le_of_le_quarter (x y : A) (ht : ‖x‖ + ‖y‖ ≤ 1 / 4) :
    ‖bch x y - (x + y) - (2 : ℚ)⁻¹ • (x * y - y * x) - bchCubicTerm x y -
      bchQuarticTerm x y - bchQuinticTerm x y - bchSexticTerm x y‖ ≤
      63 * (‖x‖ + ‖y‖) ^ 7 :=
  norm_bch_septic_remainder_le_of_le x y ht (by norm_num)
    (five_sevenths_le_two_sub_exp ht) (by norm_num)

/-- On the quarter ball, the cubic remainder has coefficient at most `5/12`. -/
lemma norm_bch_sub_add_sub_bracket_le_of_le_quarter (x y : A) (ht : ‖x‖ + ‖y‖ ≤ 1 / 4) :
    ‖bch x y - (x + y) - (2 : ℚ)⁻¹ • (x * y - y * x)‖ ≤
      5 / 12 * (‖x‖ + ‖y‖) ^ 3 := by
  have ht0 := add_nonneg (norm_nonneg x) (norm_nonneg y)
  have h₇ := norm_bch_septic_remainder_le_of_le_quarter x y ht
  have h₆ := norm_le_of_sub_le_mul_pow 6 ht0 ht h₇
    (K := 1) (by simpa only [one_mul] using norm_bchSexticTerm_le x y) (by norm_num) le_rfl
  have h₅ := norm_le_of_sub_le_mul_pow 5 ht0 ht h₆
    (K := 1) (by simpa only [one_mul] using norm_bchQuinticTerm_le x y) (by norm_num) le_rfl
  have h₄ := norm_le_of_sub_le_mul_pow 4 ht0 ht h₅ (norm_bchQuarticTerm_le x y) (by norm_num) le_rfl
  exact norm_le_of_sub_le_mul_pow 3 ht0 ht h₄ (norm_bchCubicTerm_le x y) (by norm_num) (by norm_num)

/-- A weighted input bound controls the norm of the pair for a second BCH application. -/
lemma norm_bch_add_norm_le_of_le_quarter (x y : A) {s : ℝ}
    (hxy : 2 * ‖x‖ + ‖y‖ ≤ s) (hs : s ≤ 1 / 4) :
    ‖bch x y‖ + ‖x‖ ≤ 17 / 16 * s := by
  have ht : ‖x‖ + ‖y‖ ≤ s := by linarith only [hxy, norm_nonneg x]
  have hs0 := (add_nonneg (norm_nonneg x) (norm_nonneg y)).trans ht
  have hprod : ‖x‖ * ‖y‖ ≤ s ^ 2 / 8 := by
    linarith only [pow_le_pow_left₀ (by positivity) hxy 2, four_mul_le_sq_add (2 * ‖x‖) ‖y‖]
  have hδ := (norm_le_norm_sub_add (bch x y - (x + y)) _).trans
    (add_le_add (norm_bch_sub_add_sub_bracket_le_of_le_quarter x y (ht.trans hs))
      (norm_half_commutator_le x y))
  have herr : 5 / 12 * (‖x‖ + ‖y‖) ^ 3 + ‖x‖ * ‖y‖ ≤ s / 16 := by
    calc
      _ ≤ 5 / 12 * s ^ 3 + s ^ 2 / 8 := by gcongr
      _ = (5 / 12 * s ^ 2 + s / 8) * s := by ring
      _ ≤ (5 / 12 * (1 / 4) ^ 2 + (1 / 4) / 8) * s := by gcongr
      _ ≤ s / 16 := by linarith only [hs0]
  linarith only [norm_le_norm_sub_add (bch x y) (x + y), hδ.trans herr, norm_add_le x y, hxy]

/-- The weighted input bound places the outer BCH pair in the logarithm convergence range. -/
lemma norm_bch_add_norm_lt_log_two (x y : A) {s : ℝ}
    (hxy : 2 * ‖x‖ + ‖y‖ ≤ s) (hs : s ≤ 1 / 4) :
    ‖bch x y‖ + ‖x‖ < Real.log 2 := by
  have hnorm := norm_bch_add_norm_le_of_le_quarter x y hxy hs
  have hhalf := half_lt_log_two
  linarith only [hnorm, hs, hhalf]

end Norm

end FQFP.BCH
