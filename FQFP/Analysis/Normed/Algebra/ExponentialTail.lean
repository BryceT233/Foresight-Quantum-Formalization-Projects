/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.Exponential

/-!
# Shifted factorial tail bounds

A series whose first terms vanish can be compared with a scalar exponential
tail with its own starting index. These indices differ when the majorant
contains a factorial of the degree minus a fixed offset.
-/

@[expose] public section

open Finset

namespace FQFP

private lemma hasSum_real_exp_div_tail (x : ℝ) (d : ℕ) :
    HasSum (fun j : ℕ => x ^ (j + d) / (j + d).factorial)
      (Real.exp x - ∑ i ∈ range d, x ^ i / i.factorial) := by
  simpa only [inv_mul_eq_div] using hasSum_real_exp_tail x d

/-- The norm of the shifted complex exponential series is bounded by the first scalar
term times the exponential. -/
theorem norm_tsum_complex_exp_tail_le (x : ℂ) (d : ℕ) :
    ‖∑' j : ℕ, x ^ (j + d) / (Nat.factorial (j + d) : ℂ)‖ ≤
      ‖x‖ ^ d / d.factorial * Real.exp ‖x‖ := by
  refine le_trans ?_ (real_exp_sub_sum_le_mul_exp (norm_nonneg x) d)
  exact tsum_of_norm_bounded (hasSum_real_exp_div_tail ‖x‖ d) fun j => by simp [norm_pow]

/-- Bound a series with its first `d` terms zero by an exponential tail starting at `e`. -/
lemma norm_hasSum_le_factorial_tail {B : Type*} [SeminormedAddCommGroup B]
    {u : ℕ → B} {p : B} (h : HasSum u p) (d e : ℕ) {c y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hzero : ∀ i < d, u i = 0)
    (hbound : ∀ j, ‖u (j + d)‖ ≤ c * (y ^ (j + e) / (j + e).factorial)) :
    ‖p‖ ≤ c * (y ^ e / e.factorial * Real.exp y) := by
  have ht := (hasSum_nat_add_iff' d).mpr h
  rw [sum_eq_zero (fun i hi => hzero i (mem_range.mp hi)), sub_zero] at ht
  exact (ht.norm_le_of_bounded ((hasSum_real_exp_div_tail y e).mul_left c) hbound).trans
    (mul_le_mul_of_nonneg_left (real_exp_sub_sum_le_mul_exp hy e) hc)

end FQFP
