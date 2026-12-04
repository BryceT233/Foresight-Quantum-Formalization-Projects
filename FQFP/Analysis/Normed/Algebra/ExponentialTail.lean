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

/-- The norm of the shifted complex exponential series is bounded by the first scalar
term times the exponential. -/
theorem norm_tsum_complex_exp_tail_le (x : ℂ) (d : ℕ) :
    ‖∑' j : ℕ, x ^ (j + d) / (Nat.factorial (j + d) : ℂ)‖ ≤
      ‖x‖ ^ d / d.factorial * Real.exp ‖x‖ := by
  have h := tsum_of_norm_bounded
    (f := fun j : ℕ => x ^ (j + d) / (Nat.factorial (j + d) : ℂ))
    (hasSum_real_exp_tail ‖x‖ d) (fun j => by
      simp [norm_pow, div_eq_inv_mul])
  exact (by simpa only [div_eq_inv_mul] using h : _ ≤
    Real.exp ‖x‖ - ∑ i ∈ range d, ‖x‖ ^ i / (i.factorial : ℝ)).trans
      (real_exp_sub_sum_le_mul_exp (norm_nonneg x) d)

/-- Bound a series with its first `d` terms zero by an exponential tail starting at `e`. -/
lemma norm_hasSum_le_factorial_tail {B : Type*} [NormedAddCommGroup B]
    {u : ℕ → B} {p : B} (h : HasSum u p) (d e : ℕ) {c y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hzero : ∀ i < d, u i = 0)
    (hbound : ∀ j, ‖u (j + d)‖ ≤ c * (y ^ (j + e) / (j + e).factorial)) :
    ‖p‖ ≤ c * (y ^ e / e.factorial * Real.exp y) := by
  have hs := h.summable.sum_add_tsum_nat_add d
  rw [sum_eq_zero (fun i hi => hzero i (mem_range.mp hi)), zero_add, h.tsum_eq] at hs
  rw [← hs]
  refine (tsum_of_norm_bounded ((hasSum_real_exp_tail y e).mul_left c) ?_).trans ?_
  · simpa only [div_eq_inv_mul] using hbound
  · exact mul_le_mul_of_nonneg_left (by
      simpa only [div_eq_inv_mul] using real_exp_sub_sum_le_mul_exp hy e) hc

end FQFP
