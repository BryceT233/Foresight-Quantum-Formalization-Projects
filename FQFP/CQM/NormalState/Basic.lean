/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Norming
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# Normal states on a complex Hilbert space

The density operator carries a trace-class witness. This makes conversion of the extended
nuclear norm to a real number safe, even for differences of states on infinite-dimensional
spaces. No countability assumption on an orthonormal basis is needed.
-/

@[expose] public noncomputable section

open ContinuousLinearMap TauCeti.OperatorIdealFamily
open scoped ENNReal InnerProduct ComplexOrder

/-- A normal state of the bounded operators, represented by a density operator. -/
@[ext]
structure NormalState (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying bounded operator. -/
  op : H →L[ℂ] H
  /-- Positivity of the density operator. -/
  positive : op.IsPositive
  /-- Absolute summability of the singular values. -/
  traceClass_mem : op ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule
  /-- Normalization. -/
  trace_one : op.trace = 1

namespace NormalState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace ideal on a single space. -/
abbrev ideal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  ((traceClass ℂ).operatorGauge H H).finiteSubmodule

/-- The extended nuclear norm is finite on the trace ideal. -/
theorem finite_norm {A : H →L[ℂ] H} (h : A ∈ ideal H) : A.nuclearENorm ≠ ∞ :=
  (mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top A).mp h

/-- On positive operators the real trace agrees with the nuclear norm. -/
theorem re_trace_of_positive {A : H →L[ℂ] H} (h : A.IsPositive) :
    A.trace.re = A.nuclearENorm.toReal := by
  rw [h.trace_eq_toReal_positiveTrace, h.positiveTrace_eq_nuclearENorm]
  rfl

/-- Triangle inequality for the real-valued norm on the trace ideal. -/
theorem norm_add_le_trace {A B : H →L[ℂ] H} (ha : A ∈ ideal H) (hb : B ∈ ideal H) :
    (A + B).nuclearENorm.toReal ≤ A.nuclearENorm.toReal + B.nuclearENorm.toReal := by
  rw [← ENNReal.toReal_add (finite_norm ha) (finite_norm hb)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_norm ha, finite_norm hb⟩)
    (nuclearENorm_add_le _ _)

/-- Pairing with a bounded observable costs at most its operator norm. -/
theorem norm_trace_comp_le_of_mem (A : H →L[ℂ] H) {X : H →L[ℂ] H} (hx : X ∈ ideal H) :
    ‖(A ∘L X).trace‖ ≤ ‖A‖ * X.nuclearENorm.toReal := by
  have h := enorm_trace_comp_le_mul_nuclearENorm A X
  rw [← ofReal_norm, ← ofReal_norm] at h
  have ht : ENNReal.ofReal ‖A‖ * X.nuclearENorm ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_norm hx)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using
    (ENNReal.ofReal_le_iff_le_toReal ht).mp h

/-- The state supported by a unit vector. -/
def pure (x : H) (hx : ‖x‖ = 1) : NormalState H where
  op := InnerProductSpace.rankOne ℂ x x
  positive := InnerProductSpace.isPositive_rankOne_self _
  traceClass_mem := by
    rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top, nuclearENorm_rankOne]
    exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
  trace_one := by rw [trace_rankOne, inner_self_eq_norm_sq_to_K]; simp [hx]

/-- A state has unit trace norm. -/
theorem norm_one (ρ : NormalState H) : ρ.op.nuclearENorm.toReal = 1 := by
  rw [← re_trace_of_positive ρ.positive, ρ.trace_one, Complex.one_re]

/-- Half the trace norm of the difference. -/
def traceDistance (ρ σ : NormalState H) : ℝ := (ρ.op - σ.op).nuclearENorm.toReal / 2

/-- Trace distance is nonnegative. -/
theorem traceDistance_nonneg (ρ σ : NormalState H) : 0 ≤ ρ.traceDistance σ :=
  div_nonneg ENNReal.toReal_nonneg (by norm_num)

/-- Trace distance separates normal states. -/
@[simp] theorem traceDistance_eq_zero_iff (ρ σ : NormalState H) :
    ρ.traceDistance σ = 0 ↔ ρ = σ := by
  have ht := finite_norm ((ideal H).sub_mem ρ.traceClass_mem σ.traceClass_mem)
  simp [traceDistance, ENNReal.toReal_eq_zero_iff, ht, sub_eq_zero, NormalState.ext_iff]

/-- Symmetry of trace distance. -/
theorem traceDistance_comm (ρ σ : NormalState H) : ρ.traceDistance σ = σ.traceDistance ρ := by
  unfold traceDistance
  rw [← neg_sub σ.op ρ.op, nuclearENorm_neg]

/-- Triangle inequality for normal states. -/
theorem traceDistance_triangle (ρ σ τ : NormalState H) :
    ρ.traceDistance τ ≤ ρ.traceDistance σ + σ.traceDistance τ := by
  have h := norm_add_le_trace ((ideal H).sub_mem ρ.traceClass_mem σ.traceClass_mem)
    ((ideal H).sub_mem σ.traceClass_mem τ.traceClass_mem)
  rw [sub_add_sub_cancel] at h
  unfold traceDistance
  rw [← add_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Two states have distance at most one. -/
theorem traceDistance_le_one (ρ σ : NormalState H) : ρ.traceDistance σ ≤ 1 := by
  have h := norm_add_le_trace ρ.traceClass_mem ((ideal H).neg_mem σ.traceClass_mem)
  rw [nuclearENorm_neg, ρ.norm_one, σ.norm_one, ← sub_eq_add_neg] at h
  unfold traceDistance
  linarith

section Isometry

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Trace-class membership after composition, allowing different universe levels. -/
theorem comp_mem (ρ : NormalState H) (B : K →L[ℂ] H) :
    ρ.op ∘L B ∈ ((traceClass ℂ).operatorGauge K H).finiteSubmodule := by
  rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top, ← TauCeti.schattenGauge_one]
  refine ne_of_lt ((TauCeti.schattenGauge_comp_le_right 1 _ _).trans_lt ?_)
  rw [TauCeti.schattenGauge_one]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (finite_norm ρ.traceClass_mem)) eNorm_lt_top

/-- Push a normal state forward along an isometric inclusion. -/
def map (ρ : NormalState H) (U : H →ₗᵢ[ℂ] K) : NormalState K where
  op := U.toContinuousLinearMap ∘L ρ.op ∘L U.toContinuousLinearMap†
  positive := ρ.positive.conj_adjoint _
  traceClass_mem := by
    rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top, ← TauCeti.schattenGauge_one,
      TauCeti.schattenGauge_linearIsometry_comp_comp_adjoint, TauCeti.schattenGauge_one]
    exact finite_norm ρ.traceClass_mem
  trace_one := by
    have hu := (norm_map_iff_adjoint_comp_self U.toContinuousLinearMap).mp U.norm_map
    rw [trace_comp_comm _ (ρ.comp_mem (adjoint U.toContinuousLinearMap)), comp_assoc, hu]
    exact ρ.trace_one

/-- Isometric inclusion into a possibly larger space preserves distinguishability. -/
theorem traceDistance_map (ρ σ : NormalState H) (U : H →ₗᵢ[ℂ] K) :
    (ρ.map U).traceDistance (σ.map U) = ρ.traceDistance σ := by
  change (U.toContinuousLinearMap ∘L ρ.op ∘L U.toContinuousLinearMap† -
    U.toContinuousLinearMap ∘L σ.op ∘L U.toContinuousLinearMap†).nuclearENorm.toReal / 2 = _
  rw [← comp_sub, ← sub_comp, ← TauCeti.schattenGauge_one,
    TauCeti.schattenGauge_linearIsometry_comp_comp_adjoint, TauCeti.schattenGauge_one]
  rfl

end Isometry

end NormalState
