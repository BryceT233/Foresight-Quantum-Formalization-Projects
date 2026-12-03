/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.GrowthTransport
public import FQFP.Analysis.ODE.ComplexSegmentDeriv

/-!
# Logarithmic derivative of the modified sweep cell

After subtraction of the leading physical field, the right logarithmic derivative
consists of the endpoint correction and the transported step insertion.
-/

@[expose] public noncomputable section

namespace TrotterError

open MeasureTheory Set

attribute [local instance] clockRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [NormOneClass A] {m : ℕ}

/-- The moving endpoint and the transported derivative give the right logarithmic
derivative of the actual complex comparison cell. -/
theorem deriv_sweepComplexCell_mul_reverse (H : List A) (q : ℕ) (s z : ℂ) :
    let G := segmentGenerator (fun h u ↦ sweepComparisonGenerator H q u h) s z
    deriv (sweepComplexCell H q s) z * timeOrderedExp G 1 0 =
      sweepComparisonGenerator H q (s + z) z + ∫ t in (0 : ℝ)..1, timeOrderedExp G t 1 *
        sweepStepInsertion H q (s + t * z) z * timeOrderedExp G 1 t := by
  let F (x : ℂ × ℂ) := sweepComparisonGenerator H q x.2 x.1
  have hf : ContDiff ℂ 1 F := by
    apply ((differentiable_sweepDensity.contDiff.comp contDiff_snd).smul contDiff_const).add
    apply ContDiff.sum
    intro j _
    exact (contDiff_fst.pow _).smul
      ((differentiable_sweepCorrection H _).contDiff.comp contDiff_snd)
  have he := deriv_timeOrderedExp_segment_mul_reverse F hf s z
  rw [NormedAlgebra.ext_real (parameterRealAlgebra (A := A)) clockRealAlgebra] at he
  dsimp only [F] at he
  simpa only [sweepComplexCell, smul_deriv_sweepComparisonGenerator] using! he

/-- Under the growth-scale radius conditions, the nonlinear part of the logarithmic
derivative is uniformly bounded on the entire disk by a multiple of the clock envelope. -/
theorem norm_deriv_sweepComplexCell_mul_reverse_sub_le (H : Fin m → A) (q : ℕ) {r : ℝ}
    (hJ : 0 < commutatorGrowth H) (hJ₁ : commutatorGrowth H ≤ 1)
    (hc : 2 * Real.exp 1 * commutatorGrowth H ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4)
    (hL : let K := commutatorGrowth H
      r * (m * (4 * Real.exp (1 / 4)) * (2 * Real.exp 1 * K) +
        4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp 1 * K) ^ 3) * r ^ 2) ≤ 1 / 2)
    (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    let l := List.ofFn H
    let G := segmentGenerator (fun h u ↦ sweepComparisonGenerator l q u h) s z
    ‖deriv (sweepComplexCell l q s) z * timeOrderedExp G 1 0 - sweepDensity (s + z) • l.sum‖ ≤
      ((2 * sweepCoefficientBase m) ^ 3 * (8 + 4 * (2 * Real.exp 1) ^ 3)) *
        pairCommutatorNormSum H * commutatorGrowth H * r ^ 2 * sweepWeight s := by
  let l := List.ofFn H
  let G := segmentGenerator (fun h u ↦ sweepComparisonGenerator l q u h) s z
  let X (t : ℝ) := timeOrderedExp G t 1 * sweepStepInsertion l q (s + t * z) z *
    timeOrderedExp G 1 t
  have he := norm_sweepComparisonGenerator_sub_le H q (.inl hJ₁) hr (hqr.trans (by norm_num))
    s (u := s + z) (by simpa using hz.trans hr₁) hz
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := X) (a := 0) (b := 1)
    (fun t ht ↦ by
      have h := norm_conj_sweepStepInsertion_le H q (isCommutatorGrowthBound_commutatorGrowth H)
        hJ hc hr hr₁ hqr hL s hz (t := t) (Ioc_subset_Icc_self (by simpa using ht))
      exact h)
  simp only [sub_zero, abs_one, mul_one] at hi
  dsimp only
  rw [deriv_sweepComplexCell_mul_reverse, add_sub_right_comm]
  apply (norm_add_le _ _).trans ((add_le_add he hi).trans_eq ?_)
  ring

end TrotterError
