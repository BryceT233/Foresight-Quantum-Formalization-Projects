/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Generator
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial dependence of the comparison clock on its step

Clock differentiation is complex linear on entire states. Thus a polynomial of
clock operators can be evaluated at a central complex step before acting on a state.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Polynomial

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Entire functions with the complex coefficient algebra structure. -/
def complexClockFunctions : Subalgebra ℂ (ℂ → A) where
  carrier := {f | Differentiable ℂ f}
  algebraMap_mem' _ := differentiable_const _
  add_mem' := Differentiable.add
  mul_mem' := Differentiable.mul

/-- Entire clock states admit pointwise multiplication by complex scalars. -/
instance clockComplexAlgebra : Algebra ℂ (entireClockAlgebra A) :=
  inferInstanceAs (Algebra ℂ (complexClockFunctions (A := A)))

omit [CompleteSpace A] in
/-- A complex scalar acts pointwise on a clock state. -/
theorem coe_clock_complex_smul (c : ℂ) (v : entireClockAlgebra A) (z : ℂ) :
    (c • v).val z = c • v.val z := rfl

/-- The clock field with physical potential `x` as a complex-linear operator. -/
def complexClockField (b : ℚ) (x : entireClockAlgebra A) : Module.End ℂ (entireClockAlgebra A) where
  toFun := clockField (clockDerivative A) b x
  map_add' := map_add _
  map_smul' c v := by
    apply Subtype.ext
    funext z
    have hd : deriv (fun u ↦ c • v.val u) z = c • deriv v.val z :=
      ((v.property z).hasDerivAt.const_smul c).deriv
    change b • deriv (fun u ↦ c • v.val u) z + x.val z * (c • v.val z) =
      c • (b • deriv v.val z + x.val z * v.val z)
    rw [hd, smul_add, smul_comm b c, mul_smul_comm]

/-- Restricting scalars on a clock operator recovers the rational formal-series representation. -/
def clockRestrict : Module.End ℂ (entireClockAlgebra A) →ₐ[ℚ]
    Module.End ℚ (entireClockAlgebra A) where
  toFun f := f.restrictScalars ℚ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The operator polynomial of the modified generator before multiplying by the duration. -/
def comparisonClockPolynomial (H : List A) (q : ℕ) :
    Polynomial (Module.End ℂ (entireClockAlgebra A)) :=
  C (complexClockField (-1) (sweepClockPotential H.sum)) +
    ∑ j ∈ Finset.range (q - 1), monomial (2 * j + 2)
      (Algebra.lmul ℂ _ (sweepCorrection H (2 * j + 3)))

/-- Evaluate at a central scalar in a possibly noncommutative operator ring. -/
def clockPolynomialEval (δ : ℂ) : Polynomial (Module.End ℂ (entireClockAlgebra A)) →+*
    Module.End ℂ (entireClockAlgebra A) :=
  Polynomial.eval₂RingHom' (RingHom.id _) (algebraMap ℂ _ δ)
    (fun x ↦ (Algebra.commutes δ x).symm)

/-- The generator at step `δ` as an entire clock state. -/
def comparisonClockPotential (H : List A) (q : ℕ) (δ : ℂ) : entireClockAlgebra A :=
  ⟨fun z ↦ sweepComparisonGenerator H q z δ, differentiable_sweepComparisonGenerator H q δ⟩

omit [CompleteSpace A] in
private theorem eval_monomial (δ : ℂ) (k : ℕ) (T : Module.End ℂ (entireClockAlgebra A)) :
    clockPolynomialEval δ (monomial k T) = δ ^ k • T := by
  change Polynomial.eval₂ _ _ _ = _
  rw [eval₂_monomial, RingHom.id_apply, ← map_pow, ← Algebra.commutes (δ ^ k) T,
    ← Algebra.smul_def]

omit [CompleteSpace A] in
private theorem eval_C (δ : ℂ) (T : Module.End ℂ (entireClockAlgebra A)) :
    clockPolynomialEval δ (C T) = T := by
  change Polynomial.eval₂ _ _ _ = _
  simp

/-- Polynomial evaluation recovers the duration-frozen comparison clock field. -/
theorem eval_comparisonClockPolynomial (H : List A) (q : ℕ) (δ : ℂ) :
    clockPolynomialEval δ (comparisonClockPolynomial H q) =
      complexClockField (-1) (comparisonClockPotential H q δ) := by
  rw [comparisonClockPolynomial, map_add, eval_C, map_sum]
  simp only [eval_monomial]
  ext v z
  change _ + _ = (-1 : ℚ) • (clockDerivative A v).val z +
    sweepComparisonGenerator H q z δ * v.val z
  unfold sweepComparisonGenerator
  rw [add_mul, Finset.sum_mul, ← add_assoc]
  congr 1
  let L : Module.End ℂ (entireClockAlgebra A) →ₗ[ℚ] A :=
    ((LinearMap.proj z).comp (entireClockAlgebra A).val.toLinearMap).comp
      ((LinearMap.applyₗ (R := ℚ) v).comp clockRestrict.toLinearMap)
  change L (∑ j ∈ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change δ ^ _ • ((sweepCorrection H _).val z * v.val z) = _
  rw [smul_mul_assoc]

omit [CompleteSpace A] in
/-- Evaluation is a finite sum of scalar powers times entire functions. -/
theorem clockPolynomialEval_apply (P : Polynomial (Module.End ℂ (entireClockAlgebra A)))
    (δ z : ℂ) (v : entireClockAlgebra A) :
    ((clockPolynomialEval δ P) v).val z =
      ∑ k ∈ P.support, δ ^ k • ((P.coeff k) v).val z := by
  conv_lhs => rw [← P.sum_monomial_eq]
  unfold Polynomial.sum
  rw [map_sum]
  simp only [eval_monomial, LinearMap.sum_apply]
  have hs (t : Finset ℕ) (g : ℕ → entireClockAlgebra A) :
      (∑ k ∈ t, g k).val = ∑ k ∈ t, (g k).val := map_sum (entireClockAlgebra A).val g t
  rw [hs, Finset.sum_apply]
  rfl

omit [CompleteSpace A] in
/-- Clock-polynomial evaluation is jointly continuous in step and clock. -/
theorem continuous_clockPolynomialEval_apply (P : Polynomial (Module.End ℂ (entireClockAlgebra A)))
    (v : entireClockAlgebra A) :
    Continuous (fun p : ℝ × ℝ ↦ ((clockPolynomialEval (p.1 : ℂ) P) v).val p.2) := by
  simp_rw [clockPolynomialEval_apply]
  apply continuous_finsetSum
  intro k _
  exact ((Complex.continuous_ofReal.comp continuous_fst).pow k).smul
    (((P.coeff k v).property.continuous.comp Complex.continuous_ofReal).comp continuous_snd)

end TrotterError
