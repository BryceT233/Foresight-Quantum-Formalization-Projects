/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Measurement.CopyDiscrimination

/-! # Finite and asymptotic discrimination from copies of a single signal -/

open Qudit Filter Topology

namespace FQFP.Audit

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- For pure signals the exponent on absolute inner products is twice the block size.
The receiver gets one block for one draw, including when the block is empty. -/
theorem pureCopyError [DecidableEq ι] (w : Convexity.StdSimplex ℝ ι)
    (v : ι → UnitState H) (n : ℕ) :
    let M := ((Ensemble.ofPure w v).tensorCopies n).prettyGood
    ∑ i, w.weights i * (1 - M.probability ((Density.pure (v i)).tensorCopies n) (some i)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, Real.sqrt (w.weights i * w.weights j) *
        ‖inner ℂ (v i).val (v j).val‖ ^ (2 * n) := by
  dsimp only
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, w.total_of_fintype]
  simpa only [Ensemble.successProbability, Ensemble.tensorCopies, Ensemble.ofPure, Ensemble.weight,
    Density.affinity_pure_pure, pow_mul, Real.sqrt_mul (w.weights_nonneg _)] using
    (Ensemble.ofPure w v).prettyGood_error_tensorCopies_le n

/-- Some sequence of measurements has vanishing average error exactly when the
encoding is injective on the positive-probability labels. -/
theorem reliableCopyReadout (e : Ensemble H ι) :
    (∃ M : ∀ n : ℕ, POVM (H.tensorCopies n) (Option ι),
      Tendsto (fun n => (e.tensorCopies n).successProbability (M n)) atTop (𝓝 1)) ↔
      Set.InjOn e.state {i | 0 < e.weight i} := by
  have hd : Set.InjOn e.state {i | 0 < e.weight i} ↔
      ∀ i j, i ≠ j → e.weight i ≠ 0 → e.weight j ≠ 0 → e.state i ≠ e.state j := by
    constructor
    · exact fun h i j hij hi hj he => hij (h ((e.weight_nonneg i).lt_of_ne hi.symm)
        ((e.weight_nonneg j).lt_of_ne hj.symm) he)
    · intro h i hi j hj he
      exact by_contra fun hij => h i j hij (ne_of_gt hi) (ne_of_gt hj) he
  rw [hd, ← e.tendsto_successProbability_prettyGood_tensorCopies_iff]
  refine ⟨?_, fun ht => ⟨fun n => (e.tensorCopies n).prettyGood, ht⟩⟩
  rintro ⟨M, ht⟩
  have hs := ht.pow 2
  rw [one_pow] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds ?_
    (fun n => (e.tensorCopies n).successProbability_le_one _)
  exact fun n => (e.tensorCopies n).success_sq_le_prettyGood (M n)
    ⟨some, Option.some_injective ι⟩

end FQFP.Audit
