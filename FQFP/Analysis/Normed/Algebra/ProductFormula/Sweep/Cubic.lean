/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.StrangCubic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Generator

/-!
# Cubic correction of a sweep with any number of generators

At each outer Strang pair, the derivative of the common clock density multiplies
the same physical combination as the other entry of its bracket. Its commutator
therefore vanishes, leaving the cube of the density times the physical cubic.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

private theorem cubic_clock_at (b : ℚ) (x y : A) (z : ℂ) :
    (symmetricBchCubicLieTerm (clockField (clockDerivative A) (2 * b) (sweepClockPotential x))
      (clockField (clockDerivative A) (-b) (sweepClockPotential y)) 1).val z =
      sweepDensity z ^ 3 • symmetricBchCubicLieTerm x y := by
  rw [symmetricBchCubicLieTerm_clockField _ clockDerivative_mul, symmetricBchCubicLieTerm_factored]
  let g := sweepDensity z
  let d := deriv sweepDensity z
  have hd (a : A) : (clockDerivative A (sweepClockPotential a)).val z = d • a :=
    ((differentiable_sweepDensity z).hasDerivAt.smul_const a).deriv
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one]
  change (-1 / 24 : ℚ) • ⁅(-b) • (clockDerivative A (sweepClockPotential x)).val z -
    (2 * b) • (clockDerivative A (sweepClockPotential y)).val z + ⁅g • y, g • x⁆,
    g • x + (2 : ℚ) • g • y⁆ = g ^ 3 • _
  rw [hd, hd]
  have hlin : (-b) • d • x - (2 * b) • d • y = (-b) • d • (x + (2 : ℚ) • y) := by
    rw [smul_add, smul_comm d (2 : ℚ), smul_add, smul_smul]
    simp [neg_smul, mul_comm]; abel
  rw [hlin, smul_comm (2 : ℚ) g, ← smul_add, add_lie]
  simp only [smul_lie, lie_smul, lie_self, smul_zero, zero_add]
  rw [smul_comm (-(1 : ℚ) / 24) g, smul_comm (-(1 : ℚ) / 24) g,
    smul_comm (-(1 : ℚ) / 24) g, smul_smul, smul_smul]
  ring_nf

private theorem strangClockCorrection_three_at (b : ℚ) (l : List A) (z : ℂ) :
    (strangClockCorrection (clockDerivative A) b (l.map sweepClockPotential) 3).val z =
      sweepDensity z ^ 3 • strangCubicTerm l := by
  match l with
  | [] | [_] => simp [strangClockCorrection, strangClockFields, strangClockStages, strangCubicTerm,
      expListLogCoeff_singleton_of_ne_one]
  | x :: y :: l =>
    rw [List.map_cons, List.map_cons, strangClockCorrection_cons_three]
    rw [← List.map_cons, sum_sweepClockPotential]
    rw [Subalgebra.coe_add, Pi.add_apply]
    rw [cubic_clock_at, strangClockCorrection_three_at (-b) (y :: l) z, strangCubicTerm, smul_add]

/-- At every complex time the cubic correction is the physical cubic coefficient
multiplied by the cube of the clock density. -/
theorem sweepCorrection_three (H : List A) (z : ℂ) :
    (sweepCorrection H 3).val z = sweepDensity z ^ 3 •
      expListLogCoeff ((strangClockStages (-1) H).map Prod.snd) 3 := by
  rw [expListLogCoeff_physicalStages_three]
  exact strangClockCorrection_three_at (-1) H z

end TrotterError
