/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Fidelity
public import FQFP.CQM.Qudit.Error.Channel
public import FQFP.Analysis.InnerProductSpace.TraceNormBounds

/-!
# Fidelity and trace distance

The Fuchs–van de Graaf inequalities use the existing unsquared fidelity and
half-trace-norm distance: `1 - F ≤ D ≤ sqrt (1 - F²)`.
The lower bound follows from the positive square-root estimate; the upper bound
uses Uhlmann attainment and contractivity under partial trace.
See Watrous, *The Theory of Quantum Information*, Theorem 3.33 and Lemma 3.34.

## Main results

* `Qudit.Density.one_sub_fidelity_le_traceDistance`: the lower Fuchs–van de Graaf inequality.
* `Qudit.Density.traceDistance_le_sqrt_one_sub_fidelity_sq`: the upper Fuchs–van de Graaf
  inequality.
* `Qudit.Density.traceDistance_pure_pure`: the exact trace-distance formula for pure states.
* `Qudit.Density.traceDistance_sq_add_fidelity_sq_le_one`: the square-root-free upper bound.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace Qudit

noncomputable section

namespace Density

variable {H : Qudit}

/-- The lower **Fuchs–van de Graaf bound**, with unsquared fidelity. -/
theorem one_sub_fidelity_le_traceDistance (ρ σ : Density H) :
    1 - ρ.fidelity σ ≤ ρ.traceDistance σ := by
  have h := ρ.op.sqrt_positive.re_trace_sub_mul_self_le_traceNorm σ.op.sqrt_positive
  rw [ρ.op.sqrt_mul_sqrt ρ.positive, σ.op.sqrt_mul_sqrt σ.positive] at h
  rw [LinearMap.trace_sub_mul_self, ρ.op.sqrt_mul_sqrt ρ.positive,
    σ.op.sqrt_mul_sqrt σ.positive, show LinearMap.trace ℂ H.state ρ.op = 1 from ρ.trace_one,
    show LinearMap.trace ℂ H.state σ.op = 1 from σ.trace_one] at h
  have hf : (LinearMap.trace ℂ H.state (ρ.op.sqrt * σ.op.sqrt)).re ≤ ρ.fidelity σ :=
    (Complex.re_le_norm _).trans (LinearMap.norm_trace_le_traceNorm _)
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re] at h
  dsimp only [traceDistance]
  linarith

/-- The difference of two pure densities satisfies a cubic polynomial determined by
their squared overlap. -/
lemma pure_sub_mul_self_mul_self (v w : UnitState H) :
    ((pure v).op - (pure w).op) * ((pure v).op - (pure w).op) *
        ((pure v).op - (pure w).op) =
      ((1 - ‖inner ℂ v.val w.val‖ ^ 2 : ℝ) : ℂ) • ((pure v).op - (pure w).op) := by
  have h (v w : UnitState H) : (pure v).op * (pure w).op * (pure v).op =
      (‖inner ℂ v.val w.val‖ ^ 2 : ℂ) • (pure v).op := by
    ext x
    simp only [mul_apply_eq_comp, pure_apply, inner_smul_right, smul_smul,
      LinearMap.smul_apply]
    congr 1
    rw [← inner_conj_symm w.val v.val]
    calc
      _ = (starRingEnd ℂ (inner ℂ v.val w.val) * inner ℂ v.val w.val) *
          inner ℂ v.val x := by ring
      _ = _ := by rw [Complex.conj_mul']
  calc
    _ = (pure v).op - (pure w).op - (pure v).op * (pure w).op * (pure v).op +
        (pure w).op * (pure v).op * (pure w).op := by
      noncomm_ring [pure_mul_self v, pure_mul_self w]
    _ = _ := by
      rw [h v w, h w v, norm_inner_symm w.val v.val,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
        sub_smul, one_smul, smul_sub]
      abel

/-- The real trace of the squared difference of pure densities is twice one minus
their squared overlap. -/
lemma re_trace_pure_sub_mul_self (v w : UnitState H) :
    (LinearMap.trace ℂ H.state
      (((pure v).op - (pure w).op) * ((pure v).op - (pure w).op))).re =
      2 * (1 - ‖inner ℂ v.val w.val‖ ^ 2) := by
  have ht : (LinearMap.trace ℂ H.state ((pure v).op * (pure w).op)).re =
      ‖inner ℂ v.val w.val‖ ^ 2 := expectation_pure_pure w v
  rw [LinearMap.trace_sub_mul_self, pure_mul_self, pure_mul_self,
    show LinearMap.trace ℂ H.state (pure v).op = 1 from (pure v).trace_one,
    show LinearMap.trace ℂ H.state (pure w).op = 1 from (pure w).trace_one]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ht]
  norm_num [mul_sub]

/-- For pure states the upper **Fuchs–van de Graaf bound** is an equality. -/
theorem traceDistance_pure_pure (v w : UnitState H) :
    (pure v).traceDistance (pure w) = Real.sqrt (1 - ‖inner ℂ v.val w.val‖ ^ 2) := by
  have ht : 0 ≤ 1 - ‖inner ℂ v.val w.val‖ ^ 2 := by
    rw [sub_nonneg, ← expectation_pure_pure]
    exact expectation_pure_pure_le_one w v
  rcases eq_or_lt_of_le ht with h | h
  · have he : pure w = pure v := by
      rw [← expectation_pure_pure_eq_one_iff, expectation_pure_pure]
      exact (sub_eq_zero.mp h.symm).symm
    rw [he, traceDistance_self, ← h, Real.sqrt_zero]
  · have hsym := (pure v).positive.isSymmetric.sub (pure w).positive.isSymmetric
    have he := hsym.traceNorm_mul_eq_re_trace_sq
      (Real.sqrt_nonneg (1 - ‖inner ℂ v.val w.val‖ ^ 2))
        (by
          rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
          exact pure_sub_mul_self_mul_self v w)
    rw [re_trace_pure_sub_mul_self] at he
    rw [traceDistance, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    apply mul_right_cancel₀ (Real.sqrt_pos.mpr h).ne'
    rw [he, mul_assoc, ← pow_two, Real.sq_sqrt ht]

/-- The upper **Fuchs–van de Graaf bound**, with the square of unsquared fidelity. -/
theorem traceDistance_le_sqrt_one_sub_fidelity_sq (ρ σ : Density H) :
    ρ.traceDistance σ ≤ Real.sqrt (1 - ρ.fidelity σ ^ 2) := by
  obtain ⟨ψ, φ, hψ, hφ, he⟩ := (ρ.isGreatest_purification_overlaps σ).1
  have h := (pure ψ).traceDistance_partialTraceRight_le (pure φ)
  rwa [hψ, hφ, traceDistance_pure_pure, he] at h

/-- A square-root-free form of the upper bound. -/
theorem traceDistance_sq_add_fidelity_sq_le_one (ρ σ : Density H) :
    ρ.traceDistance σ ^ 2 + ρ.fidelity σ ^ 2 ≤ 1 := by
  have ht := sub_nonneg.mpr ((sq_le_one_iff₀ (ρ.fidelity_nonneg σ)).mpr (ρ.fidelity_le_one σ))
  exact le_sub_iff_add_le.mp ((Real.le_sqrt (ρ.traceDistance_nonneg σ) ht).mp
    (ρ.traceDistance_le_sqrt_one_sub_fidelity_sq σ))

/-- The **Fuchs–van de Graaf lower bound** expressed as a lower bound on fidelity. -/
theorem one_sub_traceDistance_le_fidelity (ρ σ : Density H) :
    1 - ρ.traceDistance σ ≤ ρ.fidelity σ :=
  sub_le_comm.mp (ρ.one_sub_fidelity_le_traceDistance σ)

/-- The **Fuchs–van de Graaf upper bound** expressed as an upper bound on fidelity. -/
theorem fidelity_le_sqrt_one_sub_traceDistance_sq (ρ σ : Density H) :
    ρ.fidelity σ ≤ Real.sqrt (1 - ρ.traceDistance σ ^ 2) :=
  Real.le_sqrt_of_sq_le (le_sub_iff_add_le'.mpr (ρ.traceDistance_sq_add_fidelity_sq_le_one σ))

end Density

end

end Qudit
