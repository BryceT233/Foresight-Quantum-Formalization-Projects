/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.InnerProductSpace.NuclearNorm
public import FQFP.CQM.NormalState.Compression
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import FQFP.CQM.Qudit.Error.TraceDistance
public import FQFP.CQM.Qudit.Measurement.POVM

/-!
# Finite-dimensional normal states

The equivalence preserves expectations, trace distance and finite measurement probabilities.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Qudit

variable {H : Qudit}

/-- A qudit density operator as a normal state. -/
def Density.toNormalState (ρ : Density H) : NormalState H.state where
  op := LinearMap.toContinuousLinearMap ρ.op
  positive := ρ.op.isPositive_toContinuousLinearMap_iff.mpr ρ.positive
  traceClass_mem := by
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top,
      ← LinearMap.ofReal_traceNorm_eq_nuclearENorm]
    exact ENNReal.ofReal_ne_top
  trace_one := by
    rw [ContinuousLinearMap.trace_eq_linearMap_trace]
    exact ρ.trace_one

/-- All normal states on a qudit come from finite-dimensional density operators. -/
def densityEquivNormalState (H : Qudit) : Density H ≃ NormalState H.state where
  toFun := Density.toNormalState
  invFun ρ := {
    op := ρ.op.toLinearMap
    positive := ρ.positive.toLinearMap
    trace_one := (ContinuousLinearMap.trace_eq_linearMap_trace ρ.op).symm.trans ρ.trace_one }
  left_inv ρ := by ext; rfl
  right_inv ρ := by ext; rfl

/-- The expected value of a qudit operator is unchanged by conversion. -/
theorem Density.expectation_toNormalState (ρ : Density H) (A : Operator H) :
    ρ.toNormalState.expectation (LinearMap.toContinuousLinearMap A) = ρ.expectation A := by
  rw [NormalState.expectation, NormalState.expectationComplex,
    ContinuousLinearMap.trace_eq_linearMap_trace]
  rfl

/-- Both APIs use half the trace norm, with no dimension factor. -/
theorem Density.traceDistance_toNormalState (ρ σ : Density H) :
    ρ.toNormalState.traceDistance σ.toNormalState = ρ.traceDistance σ := by
  change (LinearMap.toContinuousLinearMap (ρ.op - σ.op)).nuclearENorm.toReal / 2 = _
  rw [← LinearMap.ofReal_traceNorm_eq_nuclearENorm,
    ENNReal.toReal_ofReal (LinearMap.traceNorm_nonneg _)]
  rfl

variable {ι : Type*} [Fintype ι]

/-- A qudit POVM acting on normal states. -/
def POVM.toNormalPOVM (M : POVM H ι) : NormalState.POVM H.state ι where
  effect i := LinearMap.toContinuousLinearMap (M.op i)
  nonneg i := ((M.op i).isPositive_toContinuousLinearMap_iff.mpr (M.positive i)).nonneg
  total := by
    rw [← map_sum, M.sum_op]
    rfl

/-- The two formulations of the Born rule give the same distribution. -/
theorem POVM.probability_toNormalPOVM (M : POVM H ι) (ρ : Density H) (i : ι) :
    M.toNormalPOVM.probability ρ.toNormalState i = M.probability ρ i :=
  ρ.expectation_toNormalState _

end Qudit

/-- Every normal state on a small Hilbert space is a trace-distance limit of embedded
qudit states. The proof uses the directed family of all finite spans, so the ambient
space need not admit a countable Hilbert basis. -/
theorem NormalState.exists_qudit_approximation {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : NormalState E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Qudit) (J : K.state →ₗᵢ[ℂ] E) (σ : Qudit.Density K),
      ρ.traceDistance (σ.toNormalState.map J) < ε := by
  classical
  let V (s : Finset E) := Submodule.span ℂ (s : Set E)
  have hv (x : E) : Filter.Tendsto (fun s => (V s).starProjection x)
      Filter.atTop (nhds x) := TauCeti.tendsto_starProjection_span_finset_atTop x
  obtain ⟨s, hp, h⟩ := (ρ.eventually_traceDistance_truncate_lt hv hε).exists
  let K := Qudit.of (V s)
  let σ : NormalState K.state := ρ.compress (V s) hp
  refine ⟨K, (V s).subtypeₗᵢ, (Qudit.densityEquivNormalState K).symm σ, ?_⟩
  have he : ((Qudit.densityEquivNormalState K).symm σ).toNormalState = σ :=
    (Qudit.densityEquivNormalState K).apply_symm_apply σ
  have hm : σ.map (V s).subtypeₗᵢ = ρ.truncate (V s) hp := ρ.map_compress (V s) hp
  rw [he, hm]
  exact h
