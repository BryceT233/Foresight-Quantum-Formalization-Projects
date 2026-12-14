/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.BCH.Basic
public import FQFP.Analysis.Normed.Algebra.ExponentialProduct

import Mathlib.Algebra.Ring.GeomSum

/-!
# Error of the homogeneous BCH truncation

Write `s = ‖a‖ + ‖b‖` and let `B` bound the finite logarithm error in units of `s ^ n`.
After clearing the denominator, this error contributes at most `B * (1 - s)` in those
units. The logarithm tail contributes at most `(1 + s) ^ n ≤ 1 + (2 ^ n - 1) * s`.
Thus `max (2 ^ n) (1 + B)` suffices throughout `s < log 2`.
-/

@[expose] public noncomputable section

open Finset

namespace FQFP.BCH

/-- The chord through the endpoints of `[0, 1]` bounds `(1 + s) ^ n`. -/
private lemma one_add_pow_le_chord {s K : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (n : ℕ) (hK : 2 ^ n ≤ K) : (1 + s) ^ n ≤ (K - 1) * s + 1 := by
  rw [add_comm 1 s, ← geom_sum_mul_add]
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ hs) _
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (∑ i ∈ range n, (1 + 1 : ℝ) ^ i) + 1 := by gcongr
    _ = 2 ^ n := by simpa only [mul_one, one_add_one_eq_two] using geom_sum_mul_add (1 : ℝ) n
    _ ≤ K := hK

/-- Combine the exponential tail and the finite logarithm error before dividing by
`2 - exp s`, so their coefficients need only be bounded at the two endpoints. -/
private lemma exp_tail_add_le {s B K : ℝ} (hs : 0 ≤ s) (hlog : s < Real.log 2)
    (n : ℕ) (hpow : 2 ^ n ≤ K) (hB : 0 ≤ B) (hK : 1 + B ≤ K) :
    (Real.exp s - 1) ^ n / (2 - Real.exp s) + B * s ^ n ≤
      K * s ^ n / (2 - Real.exp s) := by
  have hd := (exp_log_two_denominator_bounds hs hlog).1
  have hd' : 2 - Real.exp s ≤ 1 - s := by linarith only [Real.add_one_le_exp s]
  have hs1 : s ≤ 1 := by linarith only [hd, hd']
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc
    _ ≤ ((K - 1) * s + 1) * s ^ n + (K - 1) * s ^ n * (1 - s) := by
      refine add_le_add ((real_exp_sub_one_pow_le_of_le hs le_rfl hs1 n).trans
        (mul_le_mul_of_nonneg_right (one_add_pow_le_chord hs hs1 n hpow) (pow_nonneg hs n))) ?_
      have hBK : B ≤ K - 1 := by linarith only [hK]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hBK (pow_nonneg hs n)) hd' hd.le
        (mul_nonneg (hB.trans hBK) (pow_nonneg hs n))
    _ = _ := by ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Bound the error after retaining the homogeneous BCH terms of degree strictly below `n`. -/
theorem norm_bch_sub_sum_positivePowerTrunc_le (a b : A) (n : ℕ) {K : ℝ}
    (hab : ‖a‖ + ‖b‖ < Real.log 2)
    (hK : 2 ^ n ≤ K ∧ 1 + (∑ k ∈ range n, ‖logCoeff k‖) * 2 ^ (n - 1) ≤ K) :
    ‖bch a b - ∑ k ∈ range n, logCoeff k • positivePowerTrunc (expMulTerm a b) k n‖ ≤
      K * (‖a‖ + ‖b‖) ^ n / (2 - Real.exp (‖a‖ + ‖b‖)) :=
  (norm_bch_sub_le_of_logPartialSum a b _ n hab
    (norm_logPartialSum_sub_sum_positivePowerTrunc_le_weighted a b hab n)).trans
    (exp_tail_add_le (by positivity) hab n hK.1 (by positivity) hK.2)

end FQFP.BCH
