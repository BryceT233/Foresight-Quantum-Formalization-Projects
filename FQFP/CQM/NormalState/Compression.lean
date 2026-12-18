/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Measurement
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density

/-!
# Normalized orthogonal compression

An arbitrary closed subspace retains a probability mass. Conditioning on that event
requires positive mass. Commuting projections give an exact trace distance. For general
projections the unnormalized trace-norm error bounds the normalized distance.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology
open ContinuousLinearMap TauCeti.OperatorIdealFamily
open scoped ENNReal InnerProduct ComplexOrder

namespace NormalState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (ρ : NormalState H) (U : Submodule ℂ H) [U.HasOrthogonalProjection]

/-- Unnormalized compression in the ambient space, extended by zero off the subspace. -/
def cut : H →L[ℂ] H := U.starProjection ∘L ρ.op ∘L U.starProjection

/-- Probability of the subspace event. -/
def retained : ℝ := ρ.expectation U.starProjection

/-- A projection is a positive effect. -/
theorem projection_nonneg : 0 ≤ U.starProjection :=
  (U.isIdempotentElem_starProjection.isPositive_iff_isSelfAdjoint.mpr
    (isSelfAdjoint_starProjection U)).nonneg

/-- A projection is bounded above by the identity. -/
theorem projection_le_one : U.starProjection ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (projection_nonneg U)).mp
    (Submodule.starProjection_norm_le U)

/-- Retention is nonnegative. -/
theorem retained_nonneg : 0 ≤ ρ.retained U :=
  ρ.expectation_nonneg (projection_nonneg U)

/-- A subspace retains at most unit mass. -/
theorem retained_le_one : ρ.retained U ≤ 1 :=
  (ρ.expectation_mono (projection_le_one U)).trans_eq ρ.expectation_one

/-- Orthogonal compression preserves positivity. -/
theorem cut_positive : (ρ.cut U).IsPositive := by
  simpa only [cut, (isSelfAdjoint_starProjection U).adjoint_eq] using
    ρ.positive.conj_adjoint U.starProjection

/-- Orthogonal compression preserves trace-class membership. -/
theorem cut_mem : ρ.cut U ∈ ideal H :=
  comp_left_mem_finiteSubmodule _ (comp_right_mem_finiteSubmodule ρ.traceClass_mem _)

/-- Projection once more fixes the compression. -/
theorem projection_cut : U.starProjection ∘L ρ.cut U = ρ.cut U := by
  have hp : U.starProjection ∘L U.starProjection = U.starProjection :=
    U.isIdempotentElem_starProjection.eq
  rw [cut, ← comp_assoc, hp]

/-- The probability of the event equals the real trace of the compression. -/
theorem re_trace_cut : (ρ.cut U).trace.re = ρ.retained U := by
  have hp : U.starProjection ∘L U.starProjection = U.starProjection :=
    U.isIdempotentElem_starProjection.eq
  rw [cut, trace_comp_comm _ (comp_right_mem_finiteSubmodule ρ.traceClass_mem U.starProjection),
    comp_assoc, hp, ← trace_comp_comm U.starProjection ρ.traceClass_mem]
  rfl

/-- The complex trace of the compression has zero imaginary part. -/
theorem trace_cut : (ρ.cut U).trace = (ρ.retained U : ℂ) := by
  rw [← re_trace_cut, (ρ.cut_positive U).trace_eq_toReal_positiveTrace]
  rfl

/-- Postselect the subspace event and renormalize. -/
def truncate (hp : 0 < ρ.retained U) : NormalState H where
  op := ((ρ.retained U : ℂ)⁻¹) • ρ.cut U
  positive := (ρ.cut_positive U).smul_of_nonneg (by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hp.le))
  traceClass_mem := (ideal H).smul_mem _ (ρ.cut_mem U)
  trace_one := by
    rw [trace_smul, trace_cut, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

/-- The normalized compression is supported on the chosen subspace. -/
theorem projection_truncate (hp : 0 < ρ.retained U) :
    U.starProjection ∘L (ρ.truncate U hp).op = (ρ.truncate U hp).op := by
  simp only [truncate, comp_smul, projection_cut]

/-- Rescaling by the success probability recovers the original compression. -/
theorem retained_smul_truncate (hp : 0 < ρ.retained U) :
    (ρ.retained U : ℂ) • (ρ.truncate U hp).op = ρ.cut U :=
  smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _

/-- The discarded probability is always a lower bound on the disturbance. -/
theorem discarded_le_traceDistance (hp : 0 < ρ.retained U) :
    1 - ρ.retained U ≤ ρ.traceDistance (ρ.truncate U hp) := by
  have h := ρ.abs_effect_sub_le_traceDistance (ρ.truncate U hp)
    (projection_nonneg U) (projection_le_one U)
  have he : (ρ.truncate U hp).expectation U.starProjection = 1 := by
    rw [expectation, expectationComplex, projection_truncate, trace_one, Complex.one_re]
  rw [he, abs_sub_comm] at h
  exact (le_abs_self _).trans h

/-- The normalization cost in trace norm is exactly the discarded probability. -/
theorem norm_cut_sub_truncate (hp : 0 < ρ.retained U) :
    (ρ.cut U - (ρ.truncate U hp).op).nuclearENorm.toReal = 1 - ρ.retained U := by
  have h : ρ.cut U - (ρ.truncate U hp).op =
      ((ρ.retained U - 1 : ℝ) : ℂ) • (ρ.truncate U hp).op := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, retained_smul_truncate, one_smul]
  rw [h, nuclearENorm_smul, ENNReal.toReal_mul, norm_one, mul_one, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ρ.retained_le_one U))]

/-- Disturbance is at most half the sum of compression and normalization costs. -/
theorem traceDistance_truncate_le (hp : 0 < ρ.retained U) :
    ρ.traceDistance (ρ.truncate U hp) ≤
      ((ρ.op - ρ.cut U).nuclearENorm.toReal + (1 - ρ.retained U)) / 2 := by
  have h := norm_add_le_trace ((ideal H).sub_mem ρ.traceClass_mem (ρ.cut_mem U))
    ((ideal H).sub_mem (ρ.cut_mem U) (ρ.truncate U hp).traceClass_mem)
  rw [sub_add_sub_cancel, norm_cut_sub_truncate] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- A commuting cutoff discards a positive block. -/
theorem sub_cut_positive (hc : Commute U.starProjection ρ.op) :
    (ρ.op - ρ.cut U).IsPositive := by
  have he : ρ.op - ρ.cut U = ρ.cut Uᗮ := by
    change ρ.op - U.starProjection * (ρ.op * U.starProjection) =
      Uᗮ.starProjection * (ρ.op * Uᗮ.starProjection)
    rw [U.starProjection_orthogonal', ← mul_assoc, hc.eq, mul_assoc,
      U.isIdempotentElem_starProjection.eq, sub_mul, mul_sub, mul_one, one_mul, mul_sub,
      ← mul_assoc, hc.eq, mul_assoc, U.isIdempotentElem_starProjection.eq, sub_self, sub_zero]
  rw [he]
  exact ρ.cut_positive _

/-- For commuting cutoffs the trace distance is exactly the discarded probability. -/
theorem traceDistance_truncate_eq (hp : 0 < ρ.retained U) (hc : Commute U.starProjection ρ.op) :
    ρ.traceDistance (ρ.truncate U hp) = 1 - ρ.retained U := by
  refine le_antisymm ((ρ.traceDistance_truncate_le U hp).trans ?_)
    (ρ.discarded_le_traceDistance U hp)
  rw [← re_trace_of_positive (ρ.sub_cut_positive U hc),
    trace_sub ρ.traceClass_mem (ρ.cut_mem U), Complex.sub_re, ρ.trace_one, Complex.one_re,
    re_trace_cut, add_self_div_two]

/-- The trace norm of the unnormalized error controls lost mass. -/
theorem discarded_le_norm_sub_cut :
    1 - ρ.retained U ≤ (ρ.op - ρ.cut U).nuclearENorm.toReal := by
  have h := (Complex.re_le_norm _).trans
    (norm_trace_le ((ideal H).sub_mem ρ.traceClass_mem (ρ.cut_mem U)))
  rwa [trace_sub ρ.traceClass_mem (ρ.cut_mem U), Complex.sub_re, ρ.trace_one, Complex.one_re,
    re_trace_cut] at h

/-- The trace-norm error without renormalization also bounds the normalized distance. -/
theorem traceDistance_truncate_le_norm (hp : 0 < ρ.retained U) :
    ρ.traceDistance (ρ.truncate U hp) ≤ (ρ.op - ρ.cut U).nuclearENorm.toReal := by
  refine (ρ.traceDistance_truncate_le U hp).trans ?_
  linarith [ρ.discarded_le_norm_sub_cut U]

section Subspace

variable [CompleteSpace U]

/-- View the postselected state as a state of the subspace itself. -/
def compress (hp : 0 < ρ.retained U) : NormalState U where
  op := U.orthogonalProjectionOnto ∘L (ρ.truncate U hp).op ∘L U.subtypeL
  positive := by
    simpa only [Submodule.adjoint_orthogonalProjectionOnto] using
      (ρ.truncate U hp).positive.conj_adjoint U.orthogonalProjectionOnto
  traceClass_mem := comp_left_mem_finiteSubmodule _
    (comp_right_mem_finiteSubmodule (ρ.truncate U hp).traceClass_mem _)
  trace_one := by
    rw [trace_comp_comm _ (comp_right_mem_finiteSubmodule
      (ρ.truncate U hp).traceClass_mem U.subtypeL), comp_assoc,
      ← Submodule.starProjection, ← trace_comp_comm _ (ρ.truncate U hp).traceClass_mem,
      projection_truncate, trace_one]

/-- Embedding the subspace state recovers the normalized ambient compression. -/
theorem map_compress (hp : 0 < ρ.retained U) :
    (ρ.compress U hp).map U.subtypeₗᵢ = ρ.truncate U hp := by
  have hr := congrArg (adjoint : (H →L[ℂ] H) → H →L[ℂ] H) (ρ.projection_truncate U hp)
  rw [adjoint_comp, (isSelfAdjoint_starProjection U).adjoint_eq,
    (ρ.truncate U hp).positive.isSelfAdjoint.adjoint_eq] at hr
  apply NormalState.ext
  simp only [map, compress, Submodule.subtypeₗᵢ_toContinuousLinearMap,
    Submodule.adjoint_subtypeL, comp_assoc]
  change U.starProjection ∘L (ρ.truncate U hp).op ∘L U.starProjection = _
  rw [hr, projection_truncate]

end Subspace

section Convergence

variable {ι : Type*} {l : Filter ι} {V : ι → Submodule ℂ H}
    [∀ i, (V i).HasOrthogonalProjection]
    (hv : ∀ x, Tendsto (fun i => (V i).starProjection x) l (𝓝 x))

include hv

/-- Strong projection convergence implies trace-norm convergence of compressions. -/
theorem tendsto_norm_sub_cut :
    Tendsto (fun i => (ρ.op - ρ.cut (V i)).nuclearENorm.toReal) l (𝓝 0) := by
  have ht : TauCeti.schattenGauge 1 ρ.op < ∞ := by
    rw [TauCeti.schattenGauge_one]
    exact lt_top_iff_ne_top.mpr (finite_norm ρ.traceClass_mem)
  have h := TauCeti.tendsto_schattenGauge_sub_starProjection_comp_comp 1 ht hv hv
  simp only [TauCeti.schattenGauge_one] at h
  simpa only [Function.comp_def, ENNReal.toReal_zero, cut] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The success probability tends to one, with no commutation hypothesis. -/
theorem tendsto_retained : Tendsto (fun i => ρ.retained (V i)) l (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (ρ.tendsto_norm_sub_cut hv)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun i => sub_le_comm.mp (ρ.discarded_le_norm_sub_cut (V i))) (fun i => ρ.retained_le_one _)

/-- Conditioning is eventually defined, even if early projections have zero probability. -/
theorem eventually_retained_pos : ∀ᶠ i in l, 0 < ρ.retained (V i) :=
  (ρ.tendsto_retained hv).eventually (lt_mem_nhds zero_lt_one)

/-- Normalized cutoffs eventually exist within any positive trace-distance tolerance. -/
theorem eventually_traceDistance_truncate_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ hp : 0 < ρ.retained (V i), ρ.traceDistance (ρ.truncate (V i) hp) < ε := by
  filter_upwards [ρ.eventually_retained_pos hv,
    (ρ.tendsto_norm_sub_cut hv).eventually (gt_mem_nhds hε)] with i hi h
  exact ⟨hi, (ρ.traceDistance_truncate_le_norm _ hi).trans_lt h⟩

/-- Convergence along any family for which every cutoff is defined. -/
theorem tendsto_traceDistance_truncate (hp : ∀ i, 0 < ρ.retained (V i)) :
    Tendsto (fun i => ρ.traceDistance (ρ.truncate (V i) (hp i))) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ρ.tendsto_norm_sub_cut hv)
    (fun i => ρ.traceDistance_nonneg (ρ.truncate (V i) (hp i)))
    (fun i => ρ.traceDistance_truncate_le_norm _ (hp i))

end Convergence

end NormalState
