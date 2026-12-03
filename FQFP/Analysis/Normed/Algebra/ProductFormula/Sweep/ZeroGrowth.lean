/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CorrectionBound
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Growth

/-!
# Exact sweep comparison at zero commutator growth

All physical corrections vanish on the real clock, at every order. The entire
family is constant and the real infinite circuit has the same exact value.
-/

@[expose] public noncomputable section

namespace TrotterError

open NormedSpace
attribute [local instance] sweepCellRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable {m : ℕ}

/-- With zero growth the entire comparison family is constant for every truncation order. -/
theorem sweepFullEvolution_eq_exp_of_growth_zero (H : Fin m → A)
    (hJ : commutatorGrowth H = 0) (q : ℕ) (z : ℂ) :
    sweepFullEvolution (List.ofFn H) q z = exp (List.ofFn H).sum := by
  have hc (j : ℕ) (s : ℝ) : (sweepCorrection (List.ofFn H) (2 * j + 3)).val s = 0 := by
    have hh := norm_sweepCorrection_le_of_small H (q := 2 * j + 3) (n := 2 * j + 3)
      (by lia) (by lia) (.inl (by rw [hJ]; norm_num)) s (u := s) (by simp)
    exact norm_le_zero_iff.mp (by simpa [hJ] using hh)
  have he (v : ℂ) (s : ℝ) : sweepSquaredGenerator (List.ofFn H) q s v =
      sweepDensity s • (List.ofFn H).sum := by simp [sweepSquaredGenerator, hc]
  rw [← sweepFullEvolution_zero (List.ofFn H) q]
  simp only [sweepFullEvolution, he]

/-- At zero growth the infinite Strang sweep agrees with the comparison evolution at
every positive step, including steps outside the comparison disk. -/
theorem infiniteSweep_eq_sweepFullEvolution_of_growth_zero [StarRing A] [CStarRing A]
    [StarModule ℝ A] (H : Fin m → A)
    (hH : ∀ i, star (H i) = -H i) (hJ : commutatorGrowth H = 0) (q : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    (infiniteSweep H hH δ hδ : A) = sweepFullEvolution (List.ofFn H) q ((δ : ℂ) ^ 2) := by
  have hK := isCommutatorGrowthBound_commutatorGrowth H
  rw [hJ] at hK
  have hc := strangErrorConstant_le_of_growthBound hK
  have h0 := norm_finiteSweep_sub_infiniteSweep_le_of_growthBound hH hK hδ 0
  have hs := norm_suzuki2_sub_exp_le H hH (zero_le_one' ℝ)
  rw [mul_zero] at hc
  rw [le_antisymm hc (strangErrorConstant_nonneg H), zero_mul] at hs
  simp only [mul_zero, zero_mul] at h0
  rw [← sub_eq_zero.mp (norm_le_zero_iff.mp h0), finiteSweep_zero, coe_suzuki2Unitary,
    sub_eq_zero.mp (norm_le_zero_iff.mp hs), sweepFullEvolution_eq_exp_of_growth_zero H hJ,
    List.sum_ofFn]
  rw [NormedAlgebra.ext_real (sweepCellRealAlgebra (A := A)) clockRealAlgebra, clockReal_smul]
  simp

end TrotterError
