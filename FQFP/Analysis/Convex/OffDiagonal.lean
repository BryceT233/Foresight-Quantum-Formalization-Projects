/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/EntanglementFidelityBound.lean
  weighted_offDiag_sum_le_half becomes Finset.sum_weighted_offDiag_le_half.
  We index by the input first and require the bound only at positive weights.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# A weighted off-diagonal estimate

For a probability vector, the largest coordinate bounds all entries outside
its row. Within that row the remaining mass gives a complementary bound.
-/

public section

open Finset

/-- If each positive-weight row has off-diagonal sum at most `η`, weighting both
indices by the same probability vector reduces the bound to `η / 2`. Two equally
weighted indices exchanging their full allowance attain equality. -/
theorem Finset.sum_weighted_offDiag_le_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {M : ι → ι → ℝ} (hM : ∀ i j, 0 ≤ M i j) {η : ℝ}
    (hrow : ∀ i, 0 < p i → ∑ j ∈ univ.erase i, M i j ≤ η) :
    ∑ i, ∑ j ∈ univ.erase i, p i * p j * M i j ≤ η / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < p k := by
    by_contra! h
    exact one_pos.not_ge (hs ▸ sum_nonpos fun i _ => h i)
  have hη := (sum_nonneg fun j _ => hM k j).trans (hrow k hk)
  have : Nonempty ι := ⟨k⟩
  obtain ⟨a, ha⟩ := Finite.exists_max p
  have he : ∑ j ∈ univ.erase a, p j = 1 - p a := by
    rw [sum_erase_eq_sub (mem_univ a), hs]
  have bound (i : ι) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j ∈ univ.erase i, p j ≤ c) :
      ∑ j ∈ univ.erase i, p i * p j * M i j ≤ p i * c * η := by
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg hi.le hc))
    rw [mul_sum]
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h j hj) hi.le) (hM i j)
  rw [← add_sum_erase _ _ (mem_univ a)]
  have h₁ := bound a (1 - p a) ((sum_nonneg fun i _ => hp i).trans_eq he)
    (fun j hj => (single_le_sum (fun i _ => hp i) hj).trans_eq he)
  have h₂ := sum_le_sum (s := univ.erase a) fun i _ => bound i (p a) (hp a) (fun j _ => ha j)
  rw [← sum_mul, ← sum_mul, he] at h₂
  exact (add_le_add h₁ h₂).trans (by
    linarith only [mul_nonneg (sq_nonneg (2 * p a - 1)) hη])
