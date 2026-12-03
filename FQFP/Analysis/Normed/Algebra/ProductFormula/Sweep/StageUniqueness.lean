/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.StageTaylor
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Uniqueness of the clock expansion

Identical stage actions have identical formal logarithms. We recover each
operator on the real axis from the Taylor remainder and extend by analyticity.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Asymptotics Filter Finset
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

omit [CompleteSpace A] [NormedAlgebra ℚ A] in
private theorem eq_zero_of_monomial_isBigO (x : A) (n : ℕ)
    (hx : (fun h : ℝ ↦ h ^ n • x) =O[𝓝 0] fun h : ℝ ↦ h ^ (n + 1)) : x = 0 := by
  obtain ⟨C, hC⟩ := hx.bound
  have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖x‖ ≤ C * h := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hpos
    have hh' : 0 < h := hpos
    simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hh', pow_succ] at hh
    rw [abs_of_pos (mul_pos (pow_pos hh' n) hh')] at hh
    exact (le_of_mul_le_mul_left (by convert hh using 1; ring) (pow_pos hh' n) :
      ‖x‖ ≤ C * h)
  have ht : Tendsto (fun h : ℝ ↦ C * h) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ C * h) := continuous_const.mul continuous_id
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := (0 : ℝ))).tendsto
  exact norm_le_zero_iff.mp (ge_of_tendsto ht he)

/-- The order-`n` logarithm coefficient of a list of clock fields. -/
def sweepStageLogCoeff (l : List (ℚ × A)) (n : ℕ) : Module.End ℚ (entireClockAlgebra A) :=
  expListLogCoeff (l.map sweepStageField) n

private theorem log_eq_of_terms {R : Type*} [Ring R] [Algebra ℚ R] (l r : List R)
    (he : ∀ k, expListTerm l k = expListTerm r k) (n : ℕ) :
    expListLogCoeff l n = expListLogCoeff r n := by
  have hs : expListSeries l = expListSeries r :=
    PowerSeries.ext fun k ↦ by simpa only [coeff_expListSeries] using he k
  rw [← coeff_formalLog_expListSeries, ← coeff_formalLog_expListSeries, hs]

/-- Equality of all real stage actions determines their logarithms as operators on entire states. -/
theorem sweepStageLogCoeff_eq_of_action_eq (l r : List (ℚ × A))
    (hl : ∀ p ∈ l, p.1 ≠ 0) (hr : ∀ p ∈ r, p.1 ≠ 0)
    (he : ∀ (v : entireClockAlgebra A) (s h : ℝ),
      sweepStageProduct l h (fun u : ℝ ↦ v.val u) s =
        sweepStageProduct r h (fun u : ℝ ↦ v.val u) s) (n : ℕ) :
    sweepStageLogCoeff l n = sweepStageLogCoeff r n := by
  have hreal (v : entireClockAlgebra A) (s : ℝ) (k : ℕ) :
      (sweepStageCoeff l k v).val s = (sweepStageCoeff r k v).val s := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have h₁ := sweepStageProduct_sub_taylor_isBigO l hl v s 0 k
      have h₂ := sweepStageProduct_sub_taylor_isBigO r hr v s 0 k
      apply sub_eq_zero.mp
      apply eq_zero_of_monomial_isBigO _ k
      refine (h₂.sub h₁).congr_left (fun h ↦ ?_)
      simp only [zero_mul, add_zero, he, clockTaylorValue, sum_range_succ, smul_sub]
      rw [sum_congr rfl (fun i (hi : i ∈ range k) ↦
        congrArg (h ^ i • ·) (ih i (mem_range.mp hi)))]
      abel
  apply log_eq_of_terms (R := Module.End ℚ (entireClockAlgebra A))
  intro k
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (sweepStageCoeff l k v).property).eq_of_frequently_eq (z₀ := 0)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (sweepStageCoeff r k v).property)
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simpa using ha
  exact ht.frequently (Eventually.of_forall (fun s ↦ hreal v s k)).frequently

end TrotterError

