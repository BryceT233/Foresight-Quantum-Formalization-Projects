/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ExponentialListBounds
public import FQFP.RingTheory.PowerSeries.Noncommutative.Palindromic

/-!
# Operator errors for forward and reverse exponential products

The ordered exponential product agrees with the exponential of the sum through
degree one. Averaging the product with its reversal gives agreement through
degree two. Both estimates hold for arbitrary total argument norm.
-/

@[expose] public noncomputable section

open Finset NormedSpace

namespace FQFP

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [NormOneClass A] [CompleteSpace A]

private lemma norm_exp_sum_sub_sum_le_mul_exp (l : List A) (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hl : (l.map norm).sum ≤ s) :
    ‖exp l.sum - ∑ i ∈ range n, (Nat.factorial i : ℚ)⁻¹ • l.sum ^ i‖ ≤
      (s ^ n / Nat.factorial n) * Real.exp s := by
  have hsum : ‖l.sum‖ ≤ (l.map norm).sum := by simpa using norm_expListTerm_le l 1
  have hnorm := hsum.trans hl
  refine (norm_sub_sum_le_real_exp_tail _ _ _ (exp_series_hasSum_exp' (𝕂 := ℚ) l.sum) ?_ n).trans
    (real_exp_sub_sum_le_mul_exp hs n)
  intro i
  exact (norm_exp_term_le l.sum i).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity))

/-- An ordered exponential product has at most quadratic error with the full exponential tail. -/
lemma norm_prod_exp_sub_exp_sum_le (l : List A) {s : ℝ} (hs : 0 ≤ s)
    (hl : (l.map norm).sum ≤ s) :
    ‖(l.map exp).prod - exp l.sum‖ ≤ s ^ 2 * Real.exp s := by
  have h₁ := norm_prod_exp_sub_sum_le_mul_exp l 2 hs hl
  have h₂ := norm_exp_sum_sub_sum_le_mul_exp l 2 hs hl
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₁ h₂
  calc
    _ = ‖((l.map exp).prod - (1 + l.sum)) - (exp l.sum - (1 + l.sum))‖ := by
      rw [sub_sub_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The mean of the ordered and reversed exponential products has cubic operator error. -/
lemma norm_half_smul_prod_exp_add_reverse_sub_exp_sum_le (l : List A)
    {s : ℝ} (hs : 0 ≤ s) (hl : (l.map norm).sum ≤ s) :
    ‖(1 / 2 : ℚ) • ((l.map exp).prod + (l.reverse.map exp).prod) - exp l.sum‖ ≤
      s ^ 3 / 3 * Real.exp s := by
  have hrev : (l.reverse.map norm).sum ≤ s := by
    simpa only [List.map_reverse, List.sum_reverse] using hl
  let P (v : List A) := ∑ i ∈ range 3, expListTerm v i
  let Q := ∑ i ∈ range 3, (Nat.factorial i : ℚ)⁻¹ • l.sum ^ i
  have hP : (1 / 2 : ℚ) • (P l + P l.reverse) = Q := by
    have h := expListTerm_two_add_reverse l
    norm_num [P, Q, Finset.sum_range_succ, List.sum_reverse, Nat.factorial]
    rw [← h]
    module
  have h₁ := norm_prod_exp_sub_sum_le_mul_exp l 3 hs hl
  have h₂ := norm_prod_exp_sub_sum_le_mul_exp l.reverse 3 hs hrev
  have h₃ := norm_exp_sum_sub_sum_le_mul_exp l 3 hs hl
  calc
    _ = ‖(1 / 2 : ℚ) • (((l.map exp).prod - P l) + ((l.reverse.map exp).prod - P l.reverse)) -
        (exp l.sum - Q)‖ := by
      rw [← hP, ← add_sub_add_comm, smul_sub, sub_sub_sub_cancel_right]
    _ ≤ (1 / 2 : ℝ) * ((s ^ 3 / 6) * Real.exp s + (s ^ 3 / 6) * Real.exp s) +
        (s ^ 3 / 6) * Real.exp s := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      norm_num [Nat.factorial, ← Rat.norm_cast_real] at h₁ h₂ h₃ ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by norm_num : (0 : ℝ) ≤ 1 / 2)) h₃
    _ = _ := by ring

end FQFP
