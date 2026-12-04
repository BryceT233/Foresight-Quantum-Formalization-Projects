/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.InnerProductSpace.TraceNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrals in the trace norm

Apply the trace pairing before taking the norm of an operator-valued integral.
An explicit linear map allows the integrand to use its original normed space.
-/

@[expose] public section

open MeasureTheory

namespace LinearMap

/-- A scalar majorant for the trace norm bounds the image of an oriented interval integral. -/
lemma traceNorm_map_intervalIntegral_le {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] (E →ₗ[ℂ] E))
    {a b : ℝ} {f : ℝ → V} {g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ u ∈ Set.uIoc a b, traceNorm (A (f u)) ≤ g u) :
    traceNorm (A (∫ u in a..b, f u)) ≤ |∫ u in a..b, g u| := by
  let := FiniteDimensional.completeSpace ℝ V
  let L := ((traceFunctionalLinear.restrictScalars ℝ).comp A).toContinuousLinearMap
  change ‖L (∫ u in a..b, f u)‖ ≤ _
  rw [← L.intervalIntegral_comp_comm hf]
  apply intervalIntegral.norm_integral_le_abs_of_norm_le _ hg
  rw [ae_restrict_iff' measurableSet_uIoc]
  exact Filter.Eventually.of_forall h

end LinearMap
