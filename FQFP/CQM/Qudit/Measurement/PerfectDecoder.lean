/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.EnsembleDecoderBound
import FQFP.CQM.Qudit.Measurement.CoarseGrain

/-! # Exact decoding of orthogonal ensembles

The support test for an active label has no false positives. Applying the single-label
comparison at scale one therefore forces the square-root decoder to succeed with certainty.
-/

public section

namespace Qudit.Ensemble

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- The square-root decoder is exact on each positive-weight state if the corresponding
supports are pairwise orthogonal. -/
theorem probability_prettyGood_eq_one_of_orthogonal (e : Ensemble H ι)
    (h : ∀ i j, i ≠ j → e.weight i ≠ 0 → e.weight j ≠ 0 →
      (e.state i).support ⟂ (e.state j).support) (i : ι) (hi : e.weight i ≠ 0) :
    e.prettyGood.probability (e.state i) (some i) = 1 := by
  classical
  let M := POVM.ofSubmodule (H := H) (e.state i).support
  have ha : (e.state i).expectation (M.op true) = 1 :=
    (POVM.probability_ofSubmodule_eq_one_iff _ _).mpr le_rfl
  have hb : e.mix.expectation (M.op true) = e.weight i := by
    rw [expectation_mix, Finset.sum_eq_single i, ha, mul_one]
    · intro j _ hji
      by_cases hj : e.weight j = 0
      · rw [hj, zero_mul]
      exact mul_eq_zero_of_right _ ((POVM.probability_ofSubmodule_eq_zero_iff _ _).mpr
        (h j i hji hj hi))
    · simp
  have ht := e.prettyGood_test_bound i (M.op_nonneg true) (M.op_le_one true) 1
  rw [ha, hb] at ht
  refine le_antisymm (e.prettyGood.probability_le_one _ _) ?_
  apply le_of_mul_le_mul_left _ ((e.weight_nonneg i).lt_of_ne hi.symm)
  linarith only [ht]

/-- The inconclusive outcome can be assigned arbitrarily when decoding is certain. -/
lemma exists_perfect_of_prettyGood (e : Ensemble H ι)
    (h : ∀ i, e.weight i ≠ 0 → e.prettyGood.probability (e.state i) (some i) = 1) :
    ∃ M : POVM H ι, ∀ i, e.weight i ≠ 0 → M.probability (e.state i) i = 1 := by
  classical
  obtain ⟨j, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.sum_weight.trans_ne one_ne_zero)
  let M := e.prettyGood.coarseGrain (fun x => x.getD j)
  refine ⟨M, fun i hi => le_antisymm (M.probability_le_one _ _) ?_⟩
  unfold M
  rw [POVM.probability_coarseGrain, ← h i hi]
  exact Finset.single_le_sum (fun k _ => e.prettyGood.probability_nonneg _ k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

end Qudit.Ensemble
