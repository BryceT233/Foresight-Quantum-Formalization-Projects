/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/SpecialFunctions/ShannonEntropy.lean: Real.negMulLog_le_exp_neg_one.
We apply the tangent bound to x * exp 1, which also handles x = 0.
The comparisons with qaryEntropy below are local.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparing entropy continuity bounds in nats

The sharp bound uses the distance `x` while Nielsen and Chuang, Theorem 11.6,
use the full norm `2 * x`. The inequality `4 * (d - 1) ≤ d²` accounts for the
change in the dimension term.
-/

public section

namespace Real

variable {d : ℕ} {x : ℝ}

/-- Expand the alphabet size in real arithmetic for comparisons with spectral sums. -/
theorem qaryEntropy_eq_mul_log_add_binEntropy (d : ℕ) (x : ℝ) :
    qaryEntropy d x = x * log (d - 1 : ℝ) + binEntropy x := by
  simp only [qaryEntropy, Int.cast_sub, Int.cast_natCast, Int.cast_one]

/-- At the uniform distribution the entropy is the log of the alphabet size. -/
theorem qaryEntropy_one_sub_one_div (hd : 0 < d) :
    qaryEntropy d (1 - 1 / d) = log d := by
  by_cases hd1 : d = 1
  · simp [hd1]
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by lia)
  have h : (d : ℝ) ≠ 0 := by positivity
  rw [qaryEntropy_eq_mul_log_add_binEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    sub_sub_cancel, show 1 - 1 / (d : ℝ) = (d - 1 : ℝ) / d by rw [sub_div, div_self h]]
  simp only [negMulLog, log_div (by linarith : (d - 1 : ℝ) ≠ 0) h, one_div, log_inv]
  field_simp
  ring

/-- The largest value of the entropy summand on the nonnegative axis, in nats. -/
theorem negMulLog_le_exp_neg_one (hx : 0 ≤ x) : negMulLog x ≤ exp (-1) := by
  have h := negMulLog_le_one_sub_self (mul_nonneg hx (exp_pos 1).le)
  rw [negMulLog_mul, show negMulLog (exp 1) = -exp 1 by simp [negMulLog]] at h
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos 1)]
  linarith

private lemma qaryEntropy_le_log_add_negMulLog (hd : 2 ≤ d) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    qaryEntropy d x ≤ 2 * x * log d + negMulLog x + x - 2 * x * log 2 := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdim := log_le_log (show 0 < (2 : ℝ) ^ 2 * (d - 1 : ℝ) by linarith)
    (show (2 : ℝ) ^ 2 * (d - 1 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith [sq_nonneg ((d : ℝ) - 2)])
  rw [log_mul (by norm_num) (by linarith), log_pow, log_pow] at hdim
  norm_num only [Nat.cast_ofNat] at hdim
  rw [qaryEntropy_eq_mul_log_add_binEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith only [mul_le_mul_of_nonneg_left hdim hx,
    negMulLog_le_one_sub_self (sub_nonneg.mpr hx')]

/-- The sharp modulus implies the small-distance Fannes bound, even up to `x = 1/e`. -/
theorem qaryEntropy_le_fannes (hd : 2 ≤ d) (hx : 0 ≤ x) (he : x ≤ exp (-1)) :
    qaryEntropy d x ≤ 2 * x * log d + negMulLog (2 * x) := by
  have hx' := he.trans (exp_le_one_iff.mpr (by norm_num))
  have h : x ≤ negMulLog x := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    have hl := log_le_log hx he
    rw [log_exp] at hl
    rw [negMulLog]
    linarith only [mul_le_mul_of_nonneg_left hl hx.le]
  rw [negMulLog_mul, show negMulLog 2 = -2 * log 2 from rfl]
  linarith only [qaryEntropy_le_log_add_negMulLog hd hx hx', h]

/-- The unconditional Fannes bound in nats, with the maximum entropy summand `1/e`. -/
theorem qaryEntropy_le_fannes_weak (hd : 2 ≤ d) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    qaryEntropy d x ≤ 2 * x * log d + exp (-1) := by
  have hl : 1 ≤ 2 * log 2 := by linarith [log_two_gt_d9]
  linarith only [qaryEntropy_le_log_add_negMulLog hd hx hx', negMulLog_le_exp_neg_one hx,
    mul_le_mul_of_nonneg_left hl hx]

end Real
