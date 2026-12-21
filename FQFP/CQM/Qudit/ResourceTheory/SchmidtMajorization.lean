/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Convex.Majorization.Padding
public import FQFP.CQM.Qudit.ResourceTheory.PureConversion

/-!
# Majorization of squared Schmidt coefficients

The nonzero Schmidt coefficients of two states may have different index types.
Padding both lists of squared coefficients with zeros gives Nielsen's criterion
on the disjoint union of those types.

For applications, `schmidtWeightSum` handles zero padding internally. It suffices
to check the partial sums strictly below the target Schmidt rank.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit.UnitState

variable {A B C D : Qudit}

/-- Sum of the `k` largest squared Schmidt coefficients, counting missing terms as zeros. -/
noncomputable def schmidtWeightSum (ψ : UnitState (A ⊗ B)) (k : ℕ) : ℝ :=
  largestKSum (fun i => ψ.schmidtCoefficient i ^ 2) (min k ψ.schmidtRank)

/-- The empty partial sum is zero. -/
@[simp] theorem schmidtWeightSum_zero (ψ : UnitState (A ⊗ B)) : ψ.schmidtWeightSum 0 = 0 := by
  simp [schmidtWeightSum, largestKSum_zero]

/-- Every partial sum is bounded by the total squared norm. -/
theorem schmidtWeightSum_le_one (ψ : UnitState (A ⊗ B)) (k : ℕ) : ψ.schmidtWeightSum k ≤ 1 := by
  refine largestKSum_le (min_le_right _ _) fun s _ => ?_
  rw [← ψ.sum_sq_schmidtCoefficient]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _

/-- All the weight has been counted once the Schmidt rank is reached. -/
theorem schmidtWeightSum_eq_one (ψ : UnitState (A ⊗ B)) {k : ℕ} (hk : ψ.schmidtRank ≤ k) :
    ψ.schmidtWeightSum k = 1 := by
  apply (ψ.schmidtWeightSum_le_one k).antisymm
  rw [schmidtWeightSum, min_eq_right hk, ← ψ.sum_sq_schmidtCoefficient]
  simpa only [Finset.card_univ, schmidtRank] using
    sum_le_largestKSum (fun i => ψ.schmidtCoefficient i ^ 2) Finset.univ

/-- Nielsen's criterion using the partial sums of the two states individually. -/
theorem loccConvertible_iff_schmidtWeightSum_le (ψ : UnitState (A ⊗ B))
    (φ : UnitState (C ⊗ D)) :
    (Density.pure ψ).LOCCConvertible (Density.pure φ) ↔
      ∀ k, ψ.schmidtWeightSum k ≤ φ.schmidtWeightSum k :=
  (ψ.loccConvertible_iff_schmidt φ).trans
    (forall_tailSum_le_iff_largestKSum_min_le
      (x := fun i => ψ.schmidtCoefficient i ^ 2) (y := fun j => φ.schmidtCoefficient j ^ 2)
      fun _ => sq_nonneg _)

/-- Only the partial sums below the target rank need to be checked. -/
theorem loccConvertible_iff_forall_lt_schmidtRank (ψ : UnitState (A ⊗ B))
    (φ : UnitState (C ⊗ D)) :
    (Density.pure ψ).LOCCConvertible (Density.pure φ) ↔
      ∀ k < φ.schmidtRank, ψ.schmidtWeightSum k ≤ φ.schmidtWeightSum k := by
  rw [loccConvertible_iff_schmidtWeightSum_le]
  refine ⟨fun h k _ => h k, fun h k => ?_⟩
  rcases lt_or_ge k φ.schmidtRank with hk | hk
  · exact h k hk
  rw [φ.schmidtWeightSum_eq_one hk]
  exact ψ.schmidtWeightSum_le_one k

/-- Pure-state conversion by finite LOCC is equivalent to majorization of the
zero-padded vectors of squared Schmidt coefficients. -/
theorem loccConvertible_iff_majorize_schmidt (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ D)) :
    (Density.pure ψ).LOCCConvertible (Density.pure φ) ↔
      Majorize (Sum.elim (fun i => ψ.schmidtCoefficient i ^ 2) (fun _ : φ.SchmidtIndex => 0))
        (Sum.elim (fun _ : ψ.SchmidtIndex => 0) (fun i => φ.schmidtCoefficient i ^ 2)) := by
  rw [majorize_zeroPad_iff_tailSum_nonneg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    ψ.sum_sq_schmidtCoefficient φ.sum_sq_schmidtCoefficient]
  exact ψ.loccConvertible_iff_schmidt φ

/-- For every `k`, the sum of the `k` largest squared Schmidt coefficients of the
source must be at most that of the target, with zeros added for unequal ranks. -/
theorem loccConvertible_iff_largestKSum_schmidt (ψ : UnitState (A ⊗ B))
    (φ : UnitState (C ⊗ D)) :
    (Density.pure ψ).LOCCConvertible (Density.pure φ) ↔
      ∀ k, largestKSum
          (Sum.elim (fun i => ψ.schmidtCoefficient i ^ 2) (fun _ : φ.SchmidtIndex => 0)) k ≤
        largestKSum
          (Sum.elim (fun _ : ψ.SchmidtIndex => 0) (fun i => φ.schmidtCoefficient i ^ 2)) k :=
  (ψ.loccConvertible_iff_majorize_schmidt φ).trans
    (majorize_zeroPad_iff_largestKSum ψ.sum_sq_schmidtCoefficient φ.sum_sq_schmidtCoefficient)

end Qudit.UnitState
