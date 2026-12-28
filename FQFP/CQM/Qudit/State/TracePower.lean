/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Majorization
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.Convex.HardyLittlewoodPolya

/-!
# Trace powers under spectral majorization

Karamata's inequality applies to the nonnegative spectrum for every natural power.
The zeroth power counts the dimension, including the kernel.
-/

public section

namespace Qudit.Density

variable {H : Qudit}

/-- The trace of a natural power is the corresponding power sum of the eigenvalues. -/
theorem re_trace_pow_eq_sum (ρ : Density H) (k : ℕ) :
    (ρ.op ^ k).trace.re = ∑ i, ρ.eigenvalue i ^ k := by
  rw [Operator.trace, LinearMap.trace_eq_sum_inner _ ρ.eigenbasis, Complex.re_sum]
  simp only [Operator.pow_apply_of_eigenvector (ρ.apply_eigenbasis _), inner_smul_right,
    ρ.eigenbasis.inner_eq_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every natural trace power decreases weakly in the direction of greater mixing. -/
theorem Majorize.trace_pow_le {ρ σ : Density H} (h : ρ.Majorize σ) (k : ℕ) :
    (ρ.op ^ k).trace.re ≤ (σ.op ^ k).trace.re := by
  have hm : TauCeti.Majorizes ρ.eigenvalue σ.eigenvalue := by
    obtain ⟨D, hD, he⟩ := majorize_iff_exists_doublyStochastic.mp h
    exact (TauCeti.majorizes_iff_exists_doublyStochastic _ _).mpr ⟨D, hD, he.symm⟩
  rw [re_trace_pow_eq_sum, re_trace_pow_eq_sum]
  exact hm.sum_le_sum_of_convexOn (convexOn_pow k) σ.eigenvalue_nonneg

end Qudit.Density
