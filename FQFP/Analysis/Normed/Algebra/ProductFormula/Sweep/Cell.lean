/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Adjoint
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Cubic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Stage

/-!
# Evolution on a comparison cell

The duration-dependent generator is frozen at the prescribed auxiliary step.
The exact exponential for a single physical generator checks the initial and
terminal clocks and the ordering convention for the actual propagator.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP NormedSpace
open scoped RealScalar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Use the same real algebra as the finite-interval Dyson evolution. -/
local instance sweepCellRealAlgebra : NormedAlgebra ℝ A := normedAlgebraReal A

/-- Real time in the Dyson evolution acts by the corresponding complex scalar. -/
theorem sweepCellReal_smul (t : ℝ) (x : A) : t • x = (t : ℂ) • x := by
  change @SMul.smul ℝ A (sweepCellRealAlgebra (A := A)).toSMul t x = _
  rw [NormedAlgebra.ext_real sweepCellRealAlgebra clockRealAlgebra]
  exact clockReal_smul t x

/-- Comparison propagator on one cell, with later auxiliary times acting on the left. -/
def sweepComparisonCell (H : List A) (q : ℕ) (s δ : ℝ) : A :=
  timeOrderedExp (fun t : ℝ ↦ sweepComparisonGenerator H q t δ) s (s + δ)

/-- The finite comparison evolution is unitary at arbitrary real step, including negative steps. -/
theorem sweepComparisonCell_mem_unitary [StarRing A] [CStarRing A] [StarModule ℂ A]
    [StarModule ℝ A] (H : List A) (hH : ∀ a ∈ H, star a = -a) (q : ℕ) (s δ : ℝ) :
    sweepComparisonCell H q s δ ∈ unitary A := by
  unfold sweepComparisonCell
  apply timeOrderedExp_mem_unitary_of_skewAdjoint
  · exact (differentiable_sweepComparisonGenerator H q δ).continuous.comp Complex.continuous_ofReal
  · exact fun t ↦ star_sweepComparisonGenerator_real H hH q t δ

/-- All nonlinear modifications vanish on a single physical generator. -/
theorem sweepCorrection_singleton (x : A) (n : ℕ) (hn : n ≠ 1) : sweepCorrection [x] n = 0 := by
  simp [sweepCorrection, strangClockCorrection, strangClockFields, strangClockStages,
    expListLogCoeff_singleton_of_ne_one _ n hn]

private theorem sweepComparisonGenerator_singleton (x : A) (q : ℕ) (z δ : ℂ) :
    sweepComparisonGenerator [x] q z δ = sweepDensity z • x := by
  simp [sweepComparisonGenerator, fun j ↦ sweepCorrection_singleton x (2 * j + 3) (by lia)]

attribute [-instance] sweepCellRealAlgebra in
private theorem timeOrderedExp_sweepDensity_real {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] (x : B) (s u : ℝ) :
    timeOrderedExp (fun t : ℝ ↦ (sweepDensity t).re • x) s u =
      exp ((sweepTime u - sweepTime s) • x) := by
  let M (t : ℝ) := (sweepDensity t).re • x
  let U (t : ℝ) := exp ((sweepTime t - sweepTime s) • x)
  have hc : Continuous M := (Complex.continuous_re.comp (differentiable_sweepDensity.continuous.comp
    Complex.continuous_ofReal)).smul continuous_const
  have hd (t : ℝ) : HasDerivAt U (M t * U t) t := by
    have h := (hasDerivAt_exp_smul_const' x (sweepTime t - sweepTime s)).scomp t
      ((hasDerivAt_sweepTime t).sub_const (sweepTime s))
    simpa [Function.comp_def, M, U, smul_mul_assoc] using h
  have hinit : timeOrderedExp M s s = U s := by simp [U, timeOrderedExp_initial]
  exact congrFun (ode_solution_unique M hc (timeOrderedExp_hasDerivAt M hc s) hd s hinit) u

/-- Evolution under a single swept potential integrates exactly to the physical time difference. -/
theorem timeOrderedExp_sweepClockPotential (x : A) (s u : ℝ) :
    timeOrderedExp (fun t : ℝ ↦ sweepDensity t • x) s u =
      exp (((sweepTime u - sweepTime s : ℝ) : ℂ) • x) := by
  have hg (t : ℝ) : ((sweepDensity t).re : ℂ) = sweepDensity t := by
    have hh : sweepDensity t = ((Real.exp (1 + t - Real.exp t) : ℝ) : ℂ) := by
      simp [sweepDensity]
    rw [hh, Complex.ofReal_re]
  simpa only [sweepCellReal_smul, hg] using timeOrderedExp_sweepDensity_real x s u

/-- For one physical generator the cell matches the exact physical exponential at every step. -/
theorem sweepComparisonCell_singleton (x : A) (q : ℕ) (s δ : ℝ) :
    sweepComparisonCell [x] q s δ =
      exp (((sweepTime (s + δ) - sweepTime s : ℝ) : ℂ) • x) := by
  simp only [sweepComparisonCell, sweepComparisonGenerator_singleton]
  exact timeOrderedExp_sweepClockPotential x s (s + δ)

end TrotterError
