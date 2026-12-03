/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CellRemainder
public import FQFP.Analysis.Asymptotics.Pow

/-!
# Local error of the comparison cell

The Taylor polynomial of the duration-frozen evolution is itself a polynomial in
the step. Its coefficients up to order twice the comparison order agree with the
physical Strang step, and its remaining finitely many monomials have higher order.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Finset Polynomial NormedSpace Asymptotics
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

private theorem map_polynomial_qsmul {R S : Type*} [Ring R] [Ring S] [Algebra ℚ R]
    [Algebra ℚ S] (f : Polynomial R →+* S) (c : ℚ) (p : Polynomial R) :
    f (c • p) = c • f p := map_rat_smul f c p

omit [CompleteSpace A] in
private theorem eval_expPartial_mul_X (P : Polynomial (Module.End ℂ (entireClockAlgebra A)))
    (N : ℕ) (h z : ℝ) (v : entireClockAlgebra A) :
    ((clockPolynomialEval (A := A) (h : ℂ) (polynomialExpPartial
      (A := Module.End ℂ (entireClockAlgebra A)) (X * P) N)) v).val z =
      ∑ k ∈ range (N + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) •
        ((clockPolynomialEval (h : ℂ) (P ^ k)) v).val z := by
  have hx : clockPolynomialEval (A := A) (h : ℂ) X = algebraMap ℂ _ (h : ℂ) := by
    change Polynomial.eval₂ _ _ _ = _
    simp
  rw [polynomialExpPartial, map_sum]
  simp only [LinearMap.sum_apply]
  have hs (t : Finset ℕ) (g : ℕ → entireClockAlgebra A) :
      (∑ k ∈ t, g k).val = ∑ k ∈ t, (g k).val := map_sum (entireClockAlgebra A).val g t
  rw [hs, Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [map_polynomial_qsmul (R := Module.End ℂ (entireClockAlgebra A))
    (S := Module.End ℂ (entireClockAlgebra A)), map_pow, map_mul, hx,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_pow, ← map_pow]
  change (k.factorial : ℚ)⁻¹ • (h : ℂ) ^ k •
    ((clockPolynomialEval (h : ℂ) (P ^ k)) v).val z = _
  rw [← Complex.ofReal_pow, ← clockReal_smul, ← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
  simp

omit [CompleteSpace A] in
private theorem polynomial_tail_isBigO (P : Polynomial (Module.End ℂ (entireClockAlgebra A)))
    (N : ℕ) (s : ℝ) (v : entireClockAlgebra A) :
    (fun h : ℝ ↦ ((clockPolynomialEval (h : ℂ) P) v).val (s + h : ℝ) -
      ∑ k ∈ range (N + 1), h ^ k • ((P.coeff k) v).val (s + h : ℝ)) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ (N + 1)) := by
  classical
  let S := P.support ∪ range (N + 1)
  let a (k : ℕ) (h : ℝ) := h ^ k • ((P.coeff k) v).val (s + h : ℝ)
  have he (h : ℝ) : ((clockPolynomialEval (h : ℂ) P) v).val (s + h : ℝ) =
      ∑ k ∈ S, a k h := by
    rw [clockPolynomialEval_apply]
    simp only [← Complex.ofReal_pow, ← clockReal_smul]
    apply sum_subset subset_union_left
    intro k _ hk
    simp [notMem_support_iff.mp hk]
  have hsum (h : ℝ) : (∑ k ∈ S, a k h) - ∑ k ∈ range (N + 1), a k h =
      ∑ k ∈ S \ range (N + 1), a k h := by
    exact sub_eq_iff_eq_add.mpr (sum_sdiff (s₁ := range (N + 1)) (s₂ := S)
      (f := fun k ↦ a k h) subset_union_right).symm
  simp only [he]
  change (fun h ↦ (∑ k ∈ S, a k h) - ∑ k ∈ range (N + 1), a k h) =O[𝓝 0] _
  simp_rw [hsum]
  apply IsBigO.fun_sum
  intro k hk
  have hk' : N + 1 ≤ k := not_lt.mp (mem_range.not.mp (mem_sdiff.mp hk).2)
  have hp : (fun h : ℝ ↦ h ^ k) =O[𝓝 0] fun h : ℝ ↦ h ^ (N + 1) := by
    simpa only [← Real.norm_eq_abs, ← norm_pow, isBigO_norm_left, isBigO_norm_right] using
      isBigO_abs_pow_abs_pow_of_le hk'
  have hc : Continuous (fun h : ℝ ↦ ((P.coeff k) v).val (s + h : ℝ)) :=
    (((P.coeff k) v).property.continuous.comp Complex.continuous_ofReal).comp (by fun_prop)
  simpa only [a, smul_eq_mul, mul_one] using hp.smul (hc.continuousAt.isBigO_one (F := ℝ))

/-- The actual Strang step and the actual time-ordered comparison evolution agree through
order `2*q` at each fixed starting time, for both signs of the auxiliary step. -/
theorem suzuki2_sub_sweepComparisonCell_isBigO [NormOneClass A] {m : ℕ}
    (H : Fin m → A) (q : ℕ) (s : ℝ) :
    (fun h : ℝ ↦ suzuki2 H (sweepTime (s + h) - sweepTime s) -
      sweepComparisonCell (List.ofFn H) q s h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (2 * q + 1)) := by
  let l := List.ofFn H
  let P := comparisonClockPolynomial l q
  let Q := polynomialExpPartial (A := Module.End ℂ (entireClockAlgebra A)) (X * P) (2 * q)
  have hc := sweepComparisonCell_sub_frozenTaylor_isBigO l q (2 * q) s
  have ht := polynomial_tail_isBigO Q (2 * q) s 1
  have hp := suzuki2_sweep_sub_taylor_isBigO H s (2 * q)
  refine (hp.sub (hc.add ht)).congr_left (fun h ↦ ?_)
  have he := eval_expPartial_mul_X P (2 * q) h (s + h) 1
  have hsum : (∑ k ∈ range (2 * q + 1), h ^ k • ((Q.coeff k) 1).val (s + h : ℝ)) =
      clockTaylorValue (sweepStageCoeff (strangClockStages (-1) l)) 1 (2 * q) h (s + h) := by
    apply sum_congr rfl
    intro k hk
    have hh := coeff_comparisonClock_expPartial l q k (by have := mem_range.mp hk; lia)
    exact congrArg (fun T : Module.End ℚ (entireClockAlgebra A) ↦ h ^ k • (T 1).val (s + h : ℝ)) hh
  change _ - (_ - _ + (_ - _)) = _
  rw [← he, hsum]
  dsimp only [Q, P, l]
  abel

end TrotterError
