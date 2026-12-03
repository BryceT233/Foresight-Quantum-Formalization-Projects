/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Cell
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CellCoefficients

/-!
# Taylor remainder of the comparison cell

For each step the duration is varied with the generator frozen. The top
derivative on the integration segment has a uniform bound because both the
potential and the differentiated state are finite polynomials in the step.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Asymptotics Finset NormedSpace
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

private theorem eval_comparisonClockPolynomial_pow (H : List A) (q k : ℕ) (h : ℂ)
    (v : entireClockAlgebra A) :
    (clockField (clockDerivative A) (-1) (comparisonClockPotential H q h) ^ k) v =
      (clockPolynomialEval h (comparisonClockPolynomial H q ^ k)) v := by
  rw [map_pow, eval_comparisonClockPolynomial]
  exact LinearMap.congr_fun (map_pow clockRestrict (complexClockField (-1)
    (comparisonClockPotential H q h)) k).symm v

/-- Uniform frozen-duration Taylor remainder for the polynomial family of comparison generators. -/
theorem sweepComparisonCell_sub_frozenTaylor_isBigO [NormOneClass A] (H : List A) (q n : ℕ)
    (s : ℝ) :
    (fun h : ℝ ↦ sweepComparisonCell H q s h - ∑ k ∈ range (n + 1),
      ((k.factorial : ℝ)⁻¹ * h ^ k) •
        ((clockPolynomialEval (h : ℂ) (comparisonClockPolynomial H q ^ k)) 1).val (s + h : ℝ))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  let M (h : ℝ) := comparisonClockPotential H q (h : ℂ)
  let W (h : ℝ) := (clockField (clockDerivative A) (-1) (M h) ^ (n + 1)) 1
  let K := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (s - 2) (s + 2)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hM : Continuous (fun p : ℝ × ℝ ↦ (M p.1).val p.2) := by
    change Continuous (fun p : ℝ × ℝ ↦ sweepComparisonGenerator H q p.2 p.1)
    unfold sweepComparisonGenerator
    apply Continuous.add
    · exact ((differentiable_sweepDensity.continuous.comp Complex.continuous_ofReal).comp
        continuous_snd).smul continuous_const
    · apply continuous_finsetSum
      intro i _
      exact ((Complex.continuous_ofReal.comp continuous_fst).pow _).smul
        (((sweepCorrection H _).property.continuous.comp Complex.continuous_ofReal).comp
          continuous_snd)
  have hW : Continuous (fun p : ℝ × ℝ ↦ (W p.1).val p.2) := by
    simpa only [W, M, eval_comparisonClockPolynomial_pow] using
      continuous_clockPolynomialEval_apply (comparisonClockPolynomial H q ^ (n + 1)) 1
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hM.continuousOn
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn hW.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (0, s) ⟨by constructor <;> norm_num,
    by constructor <;> linarith⟩)
  refine IsBigO.of_bound (Real.exp B * D) ?_
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with h hh
  let z := s + h
  let f := clockEvolution (M h) 1 z
  have hdiff : ContDiff ℝ (n + 1 : ℕ) f := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro k _
    rw [show f = _ from rfl, iteratedDeriv_clockEvolution]
    exact fun t ↦ (hasDerivAt_clockEvolution ..).differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc 0 h) : ‖iteratedDeriv (n + 1) f t‖ ≤ Real.exp B * D := by
    rw [show f = _ from rfl, iteratedDeriv_clockEvolution]
    have hmem : h ∈ Set.Icc (-1 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
    have ht' := Set.uIcc_subset_Icc (by constructor <;> norm_num) hmem ht
    have hz : z ∈ Set.Icc (s - 2) (s + 2) := by
      dsimp [z]; constructor <;> linarith [hh.1, hh.2]
    have hzt : z - t ∈ Set.Icc (s - 2) (s + 2) := by
      dsimp [z]; constructor <;> linarith [hh.1, hh.2, ht'.1, ht'.2]
    have hcont := (M h).property.continuous.comp Complex.continuous_ofReal
    have hu := timeOrderedExp_norm_le (fun u : ℝ ↦ (M h).val u) hcont (z - t) z
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ ↦ ‖(M h).val u‖) (C := B) (a := z - t) (b := z) (fun u hu ↦ by
        simpa only [norm_norm] using hB (h, u) ⟨hmem,
          Set.uIcc_subset_Icc hzt hz (Set.uIoc_subset_uIcc hu)⟩)
    rw [Real.norm_eq_abs, sub_sub_cancel] at hi
    have htab : |t| ≤ 1 := abs_le.mpr ht'
    have hU := hu.trans (Real.exp_le_exp.mpr (hi.trans (mul_le_of_le_one_right hB₀ htab)))
    exact (norm_mul_le _ _).trans (mul_le_mul hU (hD (h, z - t) ⟨hmem, hzt⟩) (norm_nonneg _)
      (Real.exp_pos _).le)
  have ht := norm_sub_taylor_zero_le_of_iteratedDeriv_bound f n h hdiff _ hbound
  have he : f h = sweepComparisonCell H q s h := by
    change timeOrderedExp _ (z - h) z * (1 : A) = _
    rw [mul_one, show z - h = s by dsimp [z]; ring, sweepComparisonCell]
    rw [NormedAlgebra.ext_real (sweepCellRealAlgebra (A := A)) clockRealAlgebra]
    rfl
  rw [he] at ht
  simpa only [f, z, M, iteratedDeriv_clockEvolution_zero, eval_comparisonClockPolynomial_pow,
    norm_pow, Real.norm_eq_abs] using ht

end TrotterError
