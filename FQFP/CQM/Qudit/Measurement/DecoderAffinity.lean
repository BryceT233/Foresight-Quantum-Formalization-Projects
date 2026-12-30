/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PrettyGoodDiscrimination.lean:
State.one_sub_prettyGoodMeasurement_bornProb_self_le_re_trace_cfc_sqrt becomes
Ensemble.prettyGood_error_le_affinity_mix, and
State.sum_one_sub_prettyGoodMeasurement_bornProb_self_le_two_mul_sum_affinity
becomes Ensemble.prettyGood_error_le_sum_affinity.
ToMathlib/Analysis/InnerProductSpace/PrettyGoodMeasurementAmplitude.lean:
two_mul_re_trace_sub_re_trace_cfc_sqrt_mul_le_re_trace_genInvSqrt and
re_trace_cfc_sqrt_sum_mul_sum_cfc_sqrt_le motivate amplitude_bound and the final
trace estimate. We work with weighted square roots and complete squares directly,
retaining the diagonal term to remove the factor two in the average error bound.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Affinity
public import FQFP.CQM.Qudit.Measurement.EnsembleDecoderBound
import FQFP.Analysis.InnerProductSpace.TraceNormBounds

/-! # Average square-root decoding error from pairwise affinities

We bound the error by a sum over ordered pairs of distinct labels. The weights
are arbitrary, the signals may be mixed, and the average state may be singular.
The single-label estimate involves the average state, not a pairwise sum.
-/

open scoped ComplexOrder

namespace Qudit.Ensemble

variable {H : Qudit} {ι : Type*} [Fintype ι]

private lemma trace_pair_le {A B : Operator H} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    2 * (A * B).trace.re ≤ (A * A).trace.re + (B * B).trace.re := by
  have hp := star_mul_self_nonneg (A - B)
  rw [(ha.isSelfAdjoint.sub hb.isSelfAdjoint).star_eq] at hp
  have h : 0 ≤ ((A - B) * (A - B)).trace.re :=
    (LinearMap.nonneg_iff_isPositive.mp hp).re_trace_nonneg
  unfold Operator.trace at *
  rw [LinearMap.trace_sub_mul_self] at h
  norm_num [Complex.mul_re] at h
  exact h

-- A is the weighted signal root, B the mixture root and W its generalized inverse.
private lemma amplitude_bound {A B W : Operator H} (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : 0 ≤ W)
    (hba : B * W * A = A) (hwa : W * B * A = A) :
    2 * (A * A).trace.re - (B * A).trace.re ≤ (A * W * A * A).trace.re := by
  have hp := (ha.isSelfAdjoint.sub hb.isSelfAdjoint).conjugate_nonneg hw
  have h : 0 ≤ ((A - B) * W * (A - B) * A).trace.re :=
    (LinearMap.nonneg_iff_isPositive.mp hp).re_trace_mul_nonneg
      (LinearMap.nonneg_iff_isPositive.mp ha)
  rw [sub_mul, sub_mul, mul_sub, mul_sub, hba, sub_mul, sub_mul, sub_mul,
    mul_assoc A W B, mul_assoc A (W * B) A, hwa, mul_assoc B W B, mul_assoc B (W * B) A,
    hwa] at h
  simp only [Operator.trace, map_sub, Complex.sub_re] at h ⊢
  linarith only [h]

private noncomputable def signalRoot (e : Ensemble H ι) (i : ι) : Operator H :=
  Real.sqrt (e.weight i) • (e.state i).op.sqrt

private lemma signalRoot_nonneg (e : Ensemble H ι) (i : ι) : 0 ≤ e.signalRoot i :=
  smul_nonneg (Real.sqrt_nonneg _)
    (LinearMap.nonneg_iff_isPositive.mpr (e.state i).op.sqrt_positive)

private lemma signalRoot_sq (e : Ensemble H ι) (i : ι) :
    e.signalRoot i * e.signalRoot i = e.weight i • (e.state i).op := by
  rw [signalRoot, smul_mul_assoc, mul_smul_comm, smul_smul,
    Real.mul_self_sqrt (e.weight_nonneg i), Operator.sqrt_mul_sqrt _ (e.state i).positive]

private lemma project_signalRoot (e : Ensemble H ι) (i : ι) :
    e.mix.support.starProjection.toLinearMap * e.signalRoot i = e.signalRoot i := by
  by_cases hi : e.weight i = 0
  · simp [signalRoot, hi]
  have hr : LinearMap.range (e.signalRoot i) =
      LinearMap.range (e.signalRoot i * e.signalRoot i) := by
    simpa only [← Module.End.mul_eq_comp, ← LinearMap.star_eq_adjoint,
      (e.signalRoot_nonneg i).isSelfAdjoint.star_eq] using
      (e.signalRoot i).range_self_comp_adjoint.symm
  apply LinearMap.ext
  intro x
  apply Submodule.starProjection_eq_self_iff.mpr
  have hx : e.signalRoot i x ∈ LinearMap.range (e.signalRoot i) := ⟨x, rfl⟩
  rw [hr, signalRoot_sq] at hx
  obtain ⟨y, hy⟩ := hx
  exact e.range_state_le_range_mix i hi
    ⟨(e.weight i : ℂ) • y, by rw [map_smul, Complex.coe_smul]; exact hy⟩

private lemma trace_signalRoot_sq (e : Ensemble H ι) (i : ι) :
    (e.signalRoot i * e.signalRoot i).trace.re = e.weight i := by
  rw [signalRoot_sq, ← Complex.coe_smul, Operator.trace, map_smul, ← Operator.trace,
    Density.trace_one]
  simp

private lemma success_trace (e : Ensemble H ι) (i : ι) :
    let A := e.signalRoot i
    let W := e.mix.invSqrt
    (A * W * A * (A * W * A)).trace.re =
      e.weight i * e.prettyGood.probability (e.state i) (some i) := by
  intro A W
  have h : W * (A * A) * W = e.prettyGood.op (some i) := by
    unfold A W
    rw [signalRoot_sq, mul_smul_comm, smul_mul_assoc, prettyGood_op_some]
  rw [show A * W * A * (A * W * A) = A * (W * (A * A) * W * A) by simp only [mul_assoc],
    h, Operator.trace, LinearMap.trace_mul_comm, mul_assoc]
  unfold A
  rw [signalRoot_sq, mul_smul_comm]
  simp [POVM.probability, Density.expectation, Density.expectationComplex, Operator.trace]

/-- A single label's contribution to the error is bounded by its affinity with the
mixture after subtracting the prior. No division by a prior is needed. -/
public theorem prettyGood_error_le_affinity_mix (e : Ensemble H ι) (i : ι) :
    e.weight i * (1 - e.prettyGood.probability (e.state i) (some i)) ≤
      2 * (Real.sqrt (e.weight i) * e.mix.affinity (e.state i) - e.weight i) := by
  have ha := e.signalRoot_nonneg i
  have hb := LinearMap.nonneg_iff_isPositive.mpr e.mix.op.sqrt_positive
  have hw := LinearMap.nonneg_iff_isPositive.mpr e.mix.invSqrt_positive
  have h := amplitude_bound ha hb hw (by rw [Density.sqrt_mul_invSqrt, project_signalRoot])
    (by rw [Density.invSqrt_mul_sqrt, project_signalRoot])
  have ht := trace_pair_le (ha.isSelfAdjoint.conjugate_nonneg hw) ha
  have he : (e.mix.op.sqrt * e.signalRoot i).trace.re =
      Real.sqrt (e.weight i) * e.mix.affinity (e.state i) := by
    simp [signalRoot, Operator.trace, Density.affinity]
  rw [trace_signalRoot_sq, he] at h
  rw [success_trace, trace_signalRoot_sq] at ht
  linarith only [h, ht]

private lemma trace_sum_signalRoot_sq [DecidableEq ι] (e : Ensemble H ι) :
    ((∑ i, e.signalRoot i) * ∑ i, e.signalRoot i).trace.re =
      1 + ∑ i, ∑ j ∈ Finset.univ.erase i, Real.sqrt (e.weight i) * Real.sqrt (e.weight j) *
        (e.state i).affinity (e.state j) := by
  rw [Finset.sum_mul]
  simp only [Operator.trace, Finset.mul_sum, map_sum, Complex.re_sum]
  rw [← e.sum_weight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Operator.trace, trace_signalRoot_sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [signalRoot, Density.affinity, Operator.trace, mul_assoc, mul_left_comm]

/-- Average error is bounded by the ordered off-diagonal affinity sum weighted by
the geometric means of the priors. An inconclusive outcome counts as an error. -/
public theorem prettyGood_error_le_sum_affinity [DecidableEq ι] (e : Ensemble H ι) :
    1 - e.successProbability e.prettyGood ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, Real.sqrt (e.weight i) * Real.sqrt (e.weight j) *
        (e.state i).affinity (e.state j) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => e.prettyGood_error_le_affinity_mix i
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, e.sum_weight] at h
  have ht := trace_pair_le (LinearMap.nonneg_iff_isPositive.mpr e.mix.op.sqrt_positive)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => e.signalRoot_nonneg i)
  have he : (e.mix.op.sqrt * ∑ i, e.signalRoot i).trace.re =
      ∑ i, Real.sqrt (e.weight i) * e.mix.affinity (e.state i) := by
    simp [Finset.mul_sum, Operator.trace, Complex.re_sum, signalRoot, Density.affinity]
  rw [he, e.mix.op.sqrt_mul_sqrt e.mix.positive, Density.trace_one, Complex.one_re,
    trace_sum_signalRoot_sq] at ht
  unfold successProbability
  linarith only [ht, h]

end Qudit.Ensemble
