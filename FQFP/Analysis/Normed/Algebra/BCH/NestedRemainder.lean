/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.BCH.Composition

/-!
# Remainders for the two legs of symmetric BCH

For `h = a/2` and `z = bch h b`, the inner leg has inputs `(h, b)` and the outer leg
has inputs `(z, h)`. On `‖a‖ + ‖b‖ ≤ 1/4`, both pairs lie in the BCH convergence range.
The ninth-order bounds use the radii `s` and `17s/16`, respectively. Restoring the octic
and septic terms on each ball gives the corresponding seventh-order bounds.

## Main results

* `norm_bch_inner_septic_remainder_le`: inner seventh-order constant `63`.
* `norm_bch_outer_septic_remainder_le`: outer seventh-order constant `112`.
* `norm_bch_inner_nonic_remainder_le`: inner ninth-order constant `976`.
* `norm_bch_outer_nonic_remainder_le`: outer ninth-order constant `1750`.

The local `let` bindings in the statements abbreviate the actual BCH inputs; no new
polynomial or remainder is defined.
-/

@[expose] public noncomputable section

namespace FQFP.BCH

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
  [CompleteSpace A]

/-- The half-step specialization of the common composition input estimates. -/
private lemma half_input_bounds (a b : A) (hab : ‖a‖ + ‖b‖ ≤ 1 / 4) :
    let h := (2 : ℚ)⁻¹ • a
    let s := ‖a‖ + ‖b‖
    ‖h‖ + ‖b‖ ≤ s ∧ ‖bch h b‖ + ‖h‖ ≤ 17 / 16 * s := by
  dsimp only
  have hw := two_mul_norm_half_smul_add_norm_le a b
  exact ⟨by linarith only [hw, norm_nonneg ((2 : ℚ)⁻¹ • a)],
    norm_bch_add_norm_le_of_le_quarter _ _ hw hab⟩

/-- The inner seventh-order remainder has constant `63` on the symmetric input ball. -/
theorem norm_bch_inner_septic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ ≤ 1 / 4) :
    let h := (2 : ℚ)⁻¹ • a
    ‖bch h b - (h + b) - (2 : ℚ)⁻¹ • (h * b - b * h) - bchCubicTerm h b -
      bchQuarticTerm h b - bchQuinticTerm h b - bchSexticTerm h b‖ ≤
      63 * (‖a‖ + ‖b‖) ^ 7 := by
  dsimp only
  have hr := (half_input_bounds a b hab).1
  exact (norm_bch_septic_remainder_le_of_le_quarter _ _ (hr.trans hab)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 7) (by norm_num))

/-- The outer seventh-order remainder has constant `112` on the symmetric input ball. -/
theorem norm_bch_outer_septic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ ≤ 1 / 4) :
    let h := (2 : ℚ)⁻¹ • a
    let z := bch h b
    ‖bch z h - (z + h) - (2 : ℚ)⁻¹ • (z * h - h * z) - bchCubicTerm z h -
      bchQuarticTerm z h - bchQuinticTerm z h - bchSexticTerm z h‖ ≤
      112 * (‖a‖ + ‖b‖) ^ 7 := by
  dsimp only
  have hr := (half_input_bounds a b hab).2
  have ht := hr.trans (show 17 / 16 * (‖a‖ + ‖b‖) ≤ 17 / 64 by linarith only [hab])
  apply (norm_bch_septic_remainder_le_of_le _ _ ht (by norm_num)
    (eleven_sixteenths_le_two_sub_exp ht) (K := 73) (by norm_num)).trans
  calc
    _ ≤ 73 * (17 / 16 * (‖a‖ + ‖b‖)) ^ 7 := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The inner ninth-order remainder has constant `976` on the symmetric input ball. -/
theorem norm_bch_inner_nonic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ ≤ 1 / 4) :
    let h := (2 : ℚ)⁻¹ • a
    ‖bch h b - (h + b) - (2 : ℚ)⁻¹ • (h * b - b * h) - bchCubicTerm h b -
      bchQuarticTerm h b - bchQuinticTerm h b - bchSexticTerm h b -
      bchSepticTerm h b - bchOcticTerm h b‖ ≤
      976 * (‖a‖ + ‖b‖) ^ 9 := by
  dsimp only
  have hr := (half_input_bounds a b hab).1
  have hd := five_sevenths_le_two_sub_exp (hr.trans hab)
  have hconv := (hr.trans hab).trans_lt (show (1 : ℝ) / 4 < Real.log 2 by
    linarith only [half_lt_log_two])
  exact (norm_bch_nonic_remainder_le _ _ hconv).trans
    (mul_pow_div_le_mul_pow (c := 1) (d := 5 / 7) 9 (by norm_num)
      (by positivity) (by positivity) (by simpa only [one_mul] using hr)
      (by norm_num) hd (by norm_num))

/-- The outer ninth-order remainder has constant `1750` on the symmetric input ball. -/
theorem norm_bch_outer_nonic_remainder_le (a b : A) (hab : ‖a‖ + ‖b‖ ≤ 1 / 4) :
    let h := (2 : ℚ)⁻¹ • a
    let z := bch h b
    ‖bch z h - (z + h) - (2 : ℚ)⁻¹ • (z * h - h * z) - bchCubicTerm z h -
      bchQuarticTerm z h - bchQuinticTerm z h - bchSexticTerm z h -
      bchSepticTerm z h - bchOcticTerm z h‖ ≤
      1750 * (‖a‖ + ‖b‖) ^ 9 := by
  dsimp only
  have hr := (half_input_bounds a b hab).2
  have hd := eleven_sixteenths_le_two_sub_exp
    (hr.trans (show 17 / 16 * (‖a‖ + ‖b‖) ≤ 17 / 64 by linarith only [hab]))
  have hconv := norm_bch_add_norm_lt_log_two _ _ (two_mul_norm_half_smul_add_norm_le a b) hab
  exact (norm_bch_nonic_remainder_le _ _ hconv).trans
    (mul_pow_div_le_mul_pow (c := 17 / 16) (d := 11 / 16) 9 (by norm_num)
      (by positivity) (by positivity) hr (by norm_num) hd (by norm_num))

end FQFP.BCH
