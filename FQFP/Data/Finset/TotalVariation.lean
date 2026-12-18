/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Total variation on a finite set

For two weights of equal mass, an event bound controls half their ℓ¹ distance.
-/

public section

/-- The event where the first weight dominates the second attains total variation. -/
theorem Finset.sum_abs_sub_div_two_le_of_event_bound {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} {r : ℝ} (he : ∑ i, p i = ∑ i, q i)
    (h : ∀ s : Finset ι, |∑ i ∈ s, p i - ∑ i ∈ s, q i| ≤ r) :
    (∑ i, |p i - q i|) / 2 ≤ r := by
  let d := fun i => p i - q i
  let s := Finset.univ.filter fun i => 0 ≤ d i
  have hzero : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, he, sub_self]
  have hs : ∑ i, |d i| = 2 * ∑ i ∈ s, d i := by
    rw [← add_zero (∑ i, |d i|), ← hzero, ← Finset.sum_add_distrib, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ d i
    · rw [ite_eq_left hi, abs_of_nonneg hi, two_mul]
    · rw [ite_eq_right hi, abs_of_neg (not_le.mp hi), neg_add_cancel, mul_zero]
  change (∑ i, |d i|) / 2 ≤ _
  rw [hs, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  refine (le_abs_self _).trans ?_
  simpa only [d, Finset.sum_sub_distrib] using h s
