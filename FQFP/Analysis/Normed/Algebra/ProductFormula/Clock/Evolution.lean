/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Generator
public import FQFP.Analysis.ODE.TimeOrderedExp
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Characteristics of the translating comparison generator

Varying the start of a cell while holding its terminal clock fixed realizes the
formal clock derivative on actual time-ordered propagators.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Real scalar restriction for complex clock states and their real characteristics. -/
local instance clockRealAlgebra : NormedAlgebra ℝ A := .restrictScalars ℝ ℂ A

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
/-- The real scalar action on clock states is restriction of the complex action. -/
theorem clockReal_smul (a : ℝ) (x : A) : a • x = (a : ℂ) • x :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) a x

/-- Apply a time-ordered evolution to a state sampled at the initial clock. -/
def clockEvolution (M v : entireClockAlgebra A) (z h : ℝ) : A :=
  timeOrderedExp (fun t : ℝ ↦ M.val t) (z - h) z * v.val (z - h : ℝ)

/-- Restricting an entire state to the real clock gives its usual clock derivative. -/
theorem hasDerivAt_clockState_real (v : entireClockAlgebra A) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ v.val t) ((clockDerivative A v).val s) s := by
  have hf := (v.property (s : ℂ)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  simpa using! hf.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt

/-- One derivative in the duration applies the clock field to the initial state. -/
theorem hasDerivAt_clockEvolution (M v : entireClockAlgebra A) (z h : ℝ) :
    HasDerivAt (clockEvolution M v z)
      (clockEvolution M (clockField (clockDerivative A) (-1) M v) z h) h := by
  let U := timeOrderedExp (fun t : ℝ ↦ M.val t) (z - h) z
  have hM : Continuous (fun t : ℝ ↦ M.val t) :=
    M.property.continuous.comp Complex.continuous_ofReal
  have hu : HasDerivAt (fun d : ℝ ↦ timeOrderedExp (fun t : ℝ ↦ M.val t) (z - d) z)
      (- -(U * M.val (z - h : ℝ))) h := by
    apply HasDerivAt.comp_const_sub z h (f := fun a ↦ timeOrderedExp (fun t : ℝ ↦ M.val t) a z)
    have hlow := timeOrderedExp_hasDerivAt_lower _ hM (z - h) z
    rw [NormedAlgebra.ext_real (normedAlgebraReal A) (.restrictScalars ℝ ℂ A)] at hlow
    exact hlow
  have hv : HasDerivAt (fun d : ℝ ↦ v.val (z - d : ℝ))
      (- (clockDerivative A v).val (z - h : ℝ)) h := by
    apply HasDerivAt.comp_const_sub z h (f := fun a : ℝ ↦ v.val a)
    exact hasDerivAt_clockState_real v _
  convert hu.mul hv using 1
  · rfl
  change U * (((-1 : ℚ) • (clockDerivative A v) + M * v).val (z - h : ℝ)) = _
  simp [U, mul_assoc, sub_eq_add_neg, mul_add, add_comm]

/-- At every order the duration derivatives are powers of the frozen clock field. -/
theorem iteratedDeriv_clockEvolution (M v : entireClockAlgebra A) (z : ℝ) (n : ℕ) :
    iteratedDeriv n (clockEvolution M v z) =
      clockEvolution M ((clockField (clockDerivative A) (-1) M ^ n) v) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, pow_succ', mul_apply_eq_comp]
    exact funext fun h ↦ (hasDerivAt_clockEvolution ..).deriv

/-- Taylor data of the actual propagation at duration zero. -/
theorem iteratedDeriv_clockEvolution_zero (M v : entireClockAlgebra A) (z : ℝ) (n : ℕ) :
    iteratedDeriv n (clockEvolution M v z) 0 =
      ((clockField (clockDerivative A) (-1) M ^ n) v).val z := by
  rw [iteratedDeriv_clockEvolution, clockEvolution, sub_zero, timeOrderedExp_initial, one_mul]

end TrotterError
