/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.StrangClock
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Density

/-!
# The modified generator of the Strang sweep

The logarithm acts on entire functions of the auxiliary clock. Evaluating its
multiplication coefficients yields entire correction fields independent of the order
and step. Their finite truncation defines the comparison generator in
`lem:comparison-cell-matching` of *Product Formulae with Exponentially Improved Overhead*.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP

variable (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A]

/-- Algebra of entire, operator-valued clock states. -/
def entireClockAlgebra : Subalgebra ℚ (ℂ → A) where
  carrier := {f | Differentiable ℂ f}
  algebraMap_mem' _ := differentiable_const _
  add_mem' := Differentiable.add
  mul_mem' := Differentiable.mul

variable [CompleteSpace A]

/-- Clock derivative on the algebra of entire states. -/
def clockDerivative : Module.End ℚ (entireClockAlgebra A) where
  toFun f := ⟨deriv f.val, f.property.deriv⟩
  map_add' f g := Subtype.ext (funext fun s ↦ deriv_add (f.property s) (g.property s))
  map_smul' c f := by
    apply Subtype.ext
    funext s
    exact (f.property s).hasDerivAt.const_smul c |>.deriv

variable {A}

/-- The clock derivative obeys the noncommutative Leibniz rule. -/
theorem clockDerivative_mul (f g : entireClockAlgebra A) :
    clockDerivative A (f * g) = clockDerivative A f * g + f * clockDerivative A g :=
  Subtype.ext (funext fun s ↦ deriv_mul (f.property s) (g.property s))

/-- Clock-dependent physical part of a single generator. -/
def sweepClockPotential (x : A) : entireClockAlgebra A :=
  ⟨fun u ↦ sweepDensity u • x, differentiable_sweepDensity.smul_const x⟩

/-- Forming a swept potential preserves rational linear combinations of physical terms. -/
def sweepPotentialMap : A →ₗ[ℚ] entireClockAlgebra A where
  toFun := sweepClockPotential
  map_add' x y := Subtype.ext (funext fun z ↦ smul_add (sweepDensity z) x y)
  map_smul' c x := Subtype.ext (funext fun z ↦ smul_comm (sweepDensity z) c x)

omit [CompleteSpace A] in
/-- Summing the physical generators commutes with forming the swept potential. -/
theorem sum_sweepClockPotential (H : List A) :
    (H.map sweepClockPotential).sum = sweepClockPotential H.sum := by
  simpa [sweepPotentialMap] using (map_list_sum (sweepPotentialMap (A := A)) H).symm

/-- Order-`n` coefficient of the logarithm of the translating Strang step,
applied to the constant state one. -/
def sweepCorrection (H : List A) (n : ℕ) : entireClockAlgebra A :=
  strangClockCorrection (clockDerivative A) (-1) (H.map sweepClockPotential) n

/-- The order-`q` modified generator at auxiliary time `s` and auxiliary step `δ`. -/
def sweepComparisonGenerator (H : List A) (q : ℕ) (s δ : ℂ) : A :=
  sweepDensity s • H.sum + ∑ j ∈ Finset.range (q - 1),
    δ ^ (2 * j + 2) • (sweepCorrection H (2 * j + 3)).val s

/-- Every correction is entire in the clock. -/
theorem differentiable_sweepCorrection (H : List A) (n : ℕ) :
    Differentiable ℂ (sweepCorrection H n).val := (sweepCorrection H n).property

/-- At fixed step the full comparison generator is entire in the clock. -/
theorem differentiable_sweepComparisonGenerator (H : List A) (q : ℕ) (δ : ℂ) :
    Differentiable ℂ (fun z ↦ sweepComparisonGenerator H q z δ) := by
  unfold sweepComparisonGenerator
  exact (differentiable_sweepDensity.smul_const _).add (Differentiable.fun_sum
    fun i _ z ↦ (((differentiable_sweepCorrection H (2 * i + 3)) z).hasDerivAt.const_smul
      (δ ^ (2 * i + 2))).differentiableAt)

/-- The homogeneous coefficients above degree one act by pointwise multiplication. -/
theorem sweepCorrection_mul (H : List A) (n : ℕ) (hn : 1 < n) (f : entireClockAlgebra A) (s : ℂ) :
    (expListLogCoeff (strangClockFields (clockDerivative A) (-1) (H.map sweepClockPotential))
      n f).val s = (sweepCorrection H n).val s * f.val s := by
  rw [expListLogCoeff_strangClockFields _ clockDerivative_mul _ _ _ hn]
  rfl

end TrotterError
