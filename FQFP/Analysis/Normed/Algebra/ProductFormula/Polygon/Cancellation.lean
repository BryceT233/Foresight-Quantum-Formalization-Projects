/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.PolygonCancellation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Formal cancellation at the squared-sine polygon nodes

For every `q ≥ 2`, the ascending product of the rescaled series, with signs
`+,-,+,…,+` at vertices `1,…,2*q-1`, agrees with one in every degree below `q`.
This is `lem:polygon-cancellation` of Murota, Dai and Koczor,
*Product Formulae with Exponentially Improved Overhead*.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries

/-- The squared-sine node at vertex `j` of the polygon with `2 * q` vertices. -/
def polygonNode (q j : ℕ) : ℝ :=
  Real.sin (Real.pi * j / (2 * q)) ^ 2

/-- The squared-sine nodes take values in the unit interval. -/
theorem polygonNode_mem_Icc (q j : ℕ) : polygonNode q j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The unrotated formal product in ascending order, with the factor at vertex zero omitted. -/
def polygonSeries (q : ℕ) (F : (PowerSeries A)ˣ) : (PowerSeries A)ˣ :=
  ((List.range (2 * q - 1)).map fun j ↦
    Units.map (centralRescale (polygonNode q (j + 1) : ℂ)).toMonoidHom
      (alternatingFactor (j + 1) F)).prod

private theorem rotatedPolygonNode_eq_polygonNode (q j : ℕ) :
    rotatedPolygonNode (Complex.exp (2 * Real.pi * Complex.I / ↑(2 * q))) 1 j =
      (polygonNode q j : ℂ) := by
  have hang : (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ↑(2 * q)) =
      (2 * (Real.pi : ℂ) * j / (2 * q)) * Complex.I := by push_cast; ring
  rw [rotatedPolygonNode, one_mul, ← Complex.exp_natCast_mul, hang, ← Complex.exp_neg]
  rw [polygonNode, Real.sin_sq_eq_half_sub]
  push_cast
  rw [Complex.cos]
  ring_nf

omit [Algebra ℂ A] in
private theorem constantCoeff_alternatingFactor (F : (PowerSeries A)ˣ)
    (hF : constantCoeff (F : PowerSeries A) = 1) (j : ℕ) :
    constantCoeff (↑(alternatingFactor j F) : PowerSeries A) = 1 := by
  unfold alternatingFactor
  split_ifs
  · rw [show F = unitOfConstantCoeffOne (F : PowerSeries A) hF from Units.ext rfl]
    simp
  · exact hF

/-- The unrotated polygon series has constant coefficient one. -/
theorem constantCoeff_polygonSeries (q : ℕ) (F : (PowerSeries A)ˣ)
    (hF : constantCoeff (F : PowerSeries A) = 1) :
    constantCoeff (↑(polygonSeries q F) : PowerSeries A) = 1 := by
  unfold polygonSeries
  change ((constantCoeff (R := A)).toMonoidHom.comp (Units.coeHom _)) (List.prod _) = _
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  exact (constantCoeff_centralRescale _ _).trans (constantCoeff_alternatingFactor F hF _)

/-- For every `q ≥ 2`, all coefficients below degree `q` of the unrotated polygon product
minus one vanish. The coefficients of the input series lie in any associative complex algebra. -/
theorem coeff_polygonSeries_sub_one_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (F : (PowerSeries A)ˣ) (hF : constantCoeff (F : PowerSeries A) = 1)
    {n : ℕ} (hnq : n < q) :
    coeff n ((↑(polygonSeries q F) : PowerSeries A) - 1) = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [constantCoeff_polygonSeries q F hF]
  let θ : ℂ := 2 * Real.pi * Complex.I / ↑(2 * q)
  let ω := Complex.exp θ
  have hω : IsPrimitiveRoot ω (2 * q) := Complex.isPrimitiveRoot_exp _ (by lia)
  have hu : Complex.exp (θ / 2) ^ 2 = ω := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have heq : rotatedPolygonProduct q ω 1 F = polygonSeries q F := by
    unfold rotatedPolygonProduct polygonSeries
    simp_rw [show ∀ j, rotatedPolygonNode ω 1 j = (polygonNode q j : ℂ) from
      rotatedPolygonNode_eq_polygonNode q]
    conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by lia, List.prod_range_succ']
    have hzero : Units.map (centralRescale (polygonNode q 0 : ℂ)).toMonoidHom
        (alternatingFactor 0 F) = 1 := by
      apply Units.ext
      change centralRescale (polygonNode q 0 : ℂ) (↑(alternatingFactor 0 F) : PowerSeries A) = 1
      simp [polygonNode, constantCoeff_alternatingFactor F hF]
    rw [hzero, one_mul]
  rw [map_sub, coeff_one, ite_eq_right hn, sub_zero, ← heq]
  exact coeff_rotatedPolygonProduct_one_eq_zero hω hu F (by lia) hnq

end FQFP
