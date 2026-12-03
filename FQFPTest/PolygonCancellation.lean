/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Analytic
import Mathlib.Data.Matrix.Basis

/-!
# Squared-sine polygon regressions

Check the ordered factors at orders two and three, and instantiate cancellation
with a series whose first two positive coefficients are noncommuting matrix units.
-/

open FQFP PowerSeries

private theorem sin_sq_pi_div_four : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem node_two :
    polygonNode 2 1 = 1 / 2 ∧ polygonNode 2 2 = 1 ∧ polygonNode 2 3 = 1 / 2 := by
  unfold polygonNode
  norm_num
  rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    sin_sq_pi_div_four]
  norm_num [div_pow, Real.sq_sqrt]

private theorem node_three :
    polygonNode 3 1 = 1 / 4 ∧ polygonNode 3 2 = 3 / 4 ∧ polygonNode 3 3 = 1 ∧
      polygonNode 3 4 = 3 / 4 ∧ polygonNode 3 5 = 1 / 4 := by
  unfold polygonNode
  norm_num
  rw [show Real.pi * 2 / 6 = Real.pi / 3 by ring,
    show Real.pi * 3 / 6 = Real.pi / 2 by ring,
    show Real.pi * 4 / 6 = Real.pi - Real.pi / 3 by ring,
    show Real.pi * 5 / 6 = Real.pi - Real.pi / 6 by ring]
  norm_num [Real.sin_pi_sub, Real.sin_pi_div_six, div_pow, Real.sq_sqrt]

variable {A : Type*} [Ring A] [Algebra ℂ A]

private noncomputable def scaled (c : ℂ) (F : (PowerSeries A)ˣ) : (PowerSeries A)ˣ :=
  Units.map (centralRescale c).toMonoidHom F

example (F : (PowerSeries A)ˣ) :
    polygonSeries 2 F = scaled (1 / 2) F * (scaled 1 F)⁻¹ * scaled (1 / 2) F := by
  obtain ⟨h₁, h₂, h₃⟩ := node_two
  norm_num [polygonSeries, show List.range (2 * 2 - 1) = [0, 1, 2] from rfl,
    alternatingFactor, scaled, h₁, h₂, h₃, mul_assoc]

example (F : (PowerSeries A)ˣ) :
    polygonSeries 3 F =
      scaled (1 / 4) F * (scaled (3 / 4) F)⁻¹ * scaled 1 F *
        (scaled (3 / 4) F)⁻¹ * scaled (1 / 4) F := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := node_three
  norm_num [polygonSeries, show List.range (2 * 3 - 1) = [0, 1, 2, 3, 4] from rfl,
    alternatingFactor, scaled, h₁, h₂, h₃, h₄, h₅, mul_assoc]

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def matrixSeries : PowerSeries M :=
  mk fun n ↦ if n = 0 then 1 else if n = 1 then Matrix.single 0 1 1
    else if n = 2 then Matrix.single 1 0 1 else 0

private theorem matrixSeries_constant : constantCoeff matrixSeries = 1 := by
  simp [matrixSeries]

example : coeff 1 matrixSeries * coeff 2 matrixSeries ≠
    coeff 2 matrixSeries * coeff 1 matrixSeries := by
  intro h
  have h₁ : coeff 1 matrixSeries = Matrix.single 0 1 1 := by norm_num [matrixSeries]
  have h₂ : coeff 2 matrixSeries = Matrix.single 1 0 1 := by norm_num [matrixSeries]
  rw [h₁, h₂, Matrix.single_mul_single_same, Matrix.single_mul_single_same] at h
  have h₀ := congrArg (fun m : M ↦ m 0 0) h
  norm_num [Matrix.single] at h₀

example (n : ℕ) (hn : n < 3) :
    coeff n ((↑(polygonSeries 3 (unitOfConstantCoeffOne matrixSeries matrixSeries_constant)) :
      PowerSeries M) - 1) = 0 :=
  coeff_polygonSeries_sub_one_eq_zero (by decide) _ matrixSeries_constant hn

#print axioms FQFP.coeff_polygonSeries_sub_one_eq_zero
#print axioms FQFP.analyticOnNhd_polygonMap_norm_sub_one_le
