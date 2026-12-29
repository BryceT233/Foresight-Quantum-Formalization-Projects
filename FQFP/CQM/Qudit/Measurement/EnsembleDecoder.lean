/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/PrettyGoodMeasurement.lean: POVM.prettyGood and its
elements_some and elements_none formulas become Ensemble.prettyGood and its effect formulas.
AxQM/Postulates/API/PrettyGoodDiscrimination.lean: State.prettyGoodMeasurement,
prettyGoodMeasurement_bornProb_none_self_eq_zero, one_sub_prettyGoodMeasurement_bornProb_self_eq_sum
and prettyGoodMeasurement_bornProb_some_comm become the ensemble decoder, its support test,
error decomposition and detailed balance. We use arbitrary priors including zero weights.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Support
public import FQFP.CQM.Qudit.State.Spectral.InverseSqrt

/-!
# Exact square-root decoding of mixed-state ensembles

Use the prior-weighted states as effects and normalize on the support of the average
density. The unused subspace is reported as `none`. For a positive-prior signal the
outcome is always a label, possibly a wrong one. The joint probabilities of the
prepared and decoded labels are symmetric.
-/

@[expose] public noncomputable section

open scoped ComplexOrder

namespace Qudit.Ensemble

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- The pretty-good measurement of a finite ensemble. The failure effect is exactly
the projection onto the kernel of the average density. -/
def prettyGood (e : Ensemble H ι) : POVM H (Option ι) where
  op k := k.elim (1 - e.mix.support.starProjection.toLinearMap)
    (fun i => e.weight i • (e.mix.invSqrt * (e.state i).op * e.mix.invSqrt))
  positive := by
    rintro (_ | i)
    · exact (POVM.ofSubmodule e.mix.support).positive false
    · apply LinearMap.nonneg_iff_isPositive.mp
      exact smul_nonneg (e.weight_nonneg i) (IsSelfAdjoint.conjugate_nonneg
        (LinearMap.nonneg_iff_isPositive.mpr (e.state i).positive)
        e.mix.invSqrt_positive.isSelfAdjoint)
  sum_op := by
    rw [Fintype.sum_option]
    change 1 - e.mix.support.starProjection.toLinearMap +
      ∑ i, e.weight i • (e.mix.invSqrt * (e.state i).op * e.mix.invSqrt) = 1
    have h (i : ι) : e.weight i • (e.mix.invSqrt * (e.state i).op * e.mix.invSqrt) =
        e.mix.invSqrt * (e.weight i • (e.state i).op) * e.mix.invSqrt := by
      rw [mul_smul_comm, smul_mul_assoc]
    simp_rw [h]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← e.op_mix_real, e.mix.invSqrt_mul_op_mul_invSqrt,
      sub_add_cancel]

/-- Each label effect includes its prior, and hence vanishes for a zero prior. -/
lemma prettyGood_op_some (e : Ensemble H ι) (i : ι) :
    e.prettyGood.op (some i) =
      e.weight i • (e.mix.invSqrt * (e.state i).op * e.mix.invSqrt) := rfl

/-- The inconclusive effect is the complementary projection. -/
lemma prettyGood_op_none (e : Ensemble H ι) :
    e.prettyGood.op none = 1 - e.mix.support.starProjection.toLinearMap := rfl

/-- Precisely the states supported on the mixture always produce a label. -/
theorem probability_prettyGood_none_eq_zero_iff (e : Ensemble H ι) (ρ : Density H) :
    e.prettyGood.probability ρ none = 0 ↔ ρ.support ≤ e.mix.support := by
  rw [POVM.probability_eq_zero_iff, prettyGood_op_none, ← ContinuousLinearMap.toLinearMap_one,
    ← ContinuousLinearMap.toLinearMap_sub, ← Submodule.starProjection_orthogonal',
    Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]

/-- All the error on a positive-prior input is confusion with other labels. -/
theorem prettyGood_error_eq_sum [DecidableEq ι] (e : Ensemble H ι) (i : ι)
    (hi : e.weight i ≠ 0) :
    1 - e.prettyGood.probability (e.state i) (some i) =
      ∑ j ∈ Finset.univ.erase i, e.prettyGood.probability (e.state i) (some j) := by
  have h := e.prettyGood.sum_probability (e.state i)
  rw [Fintype.sum_option, (e.probability_prettyGood_none_eq_zero_iff _).mpr
    (e.range_state_le_range_mix i hi), zero_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  linarith only [h]

/-- The joint probability of input `i` and output `j` is unchanged on exchanging them.
Conditional probabilities alone need not agree when priors differ. -/
theorem prettyGood_detailedBalance (e : Ensemble H ι) (i j : ι) :
    e.weight i * e.prettyGood.probability (e.state i) (some j) =
      e.weight j * e.prettyGood.probability (e.state j) (some i) := by
  rw [POVM.probability, POVM.probability, prettyGood_op_some, prettyGood_op_some,
    Density.expectation_smul, Density.expectation_smul, mul_left_comm]
  unfold Density.expectation Density.expectationComplex Operator.trace
  rw [mul_assoc (e.mix.invSqrt * (e.state j).op),
    mul_assoc (e.mix.invSqrt * (e.state i).op), LinearMap.trace_mul_comm]

/-- Sandwiching a decoder effect by the square root of the mixture recovers the
unnormalized input. This also covers zero priors and singular average states. -/
theorem sqrt_mul_prettyGood_mul_sqrt (e : Ensemble H ι) (i : ι) :
    e.mix.op.sqrt * e.prettyGood.op (some i) * e.mix.op.sqrt =
      e.weight i • (e.state i).op := by
  rw [prettyGood_op_some, mul_smul_comm, smul_mul_assoc]
  by_cases hi : e.weight i = 0
  · rw [hi, zero_smul, zero_smul]
  let P := e.mix.support.starProjection.toLinearMap
  have hl : P * (e.state i).op = (e.state i).op := LinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.mpr (e.range_state_le_range_mix i hi ⟨x, rfl⟩)
  have hp : P.adjoint = P := e.mix.support.starProjection_isSymmetric.adjoint_eq
  have hr : (e.state i).op * P = (e.state i).op := by
    simpa only [Module.End.mul_eq_comp, LinearMap.adjoint_comp, hp, Density.adjoint_op] using
      congrArg LinearMap.adjoint hl
  rw [← mul_assoc, ← mul_assoc, e.mix.sqrt_mul_invSqrt, hl, mul_assoc,
    e.mix.invSqrt_mul_sqrt, hr]

end Qudit.Ensemble
