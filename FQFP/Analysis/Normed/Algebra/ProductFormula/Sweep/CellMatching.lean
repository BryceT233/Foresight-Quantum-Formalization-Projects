/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Polynomial
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Cell
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.StageTaylor
public import FQFP.RingTheory.PowerSeries.Noncommutative.PolynomialExponential
import FQFP.Analysis.Asymptotics.Pow
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Local error of the comparison cell

The Taylor polynomial of the duration-frozen evolution is itself a polynomial in
the step. Its coefficients up to order twice the comparison order agree with the
physical Strang step, and its remaining finitely many monomials have higher order.
-/

@[expose] public noncomputable section

namespace TrotterError

/-!
## Common coefficients of the comparison cell

Multiplying the comparison generator polynomial by its duration produces precisely
the truncated logarithm. Its finite exponential therefore has the same Taylor
coefficients as the physical product through order twice the comparison order.
-/

section Coefficients

open FQFP Finset Polynomial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

private theorem restrict_coeff_clockPolynomial (H : List A) (q k : ℕ) :
    clockRestrict (A := A) ((X * comparisonClockPolynomial H q).coeff k) =
      PowerSeries.coeff k (strangClockLogTrunc (clockDerivative A) (-1) (H.map sweepClockPotential)
        q) := by
  rw [strangClockLogTrunc, PowerSeries.coeff_mk]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, comparisonClockPolynomial, coeff_add, finsetSum_coeff]
    by_cases hk : k = 0
    · subst k
      simp only [coeff_C_zero, Algebra.coe_lmul_eq_mul, coeff_monomial, ne_eq, Nat.right_eq_add,
        Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, and_false,
        not_false_eq_true, Finsupp.single_eq_of_ne, sum_const_zero, add_zero, zero_add, ↓reduceIte]
      rw [sum_sweepClockPotential]
      ext v
      rfl
    · simp only [coeff_C, hk, ite_false, zero_add, Nat.succ_inj]
      by_cases hj : ∃ j < q - 1, 2 * j + 2 = k
      · obtain ⟨j, hj, rfl⟩ := hj
        have hodd : Odd (2 * j + 2 + 1) := ⟨j + 1, by ring⟩
        have hlt : 2 * j + 2 + 1 < 2 * q := by lia
        simp only [hlt, hodd, and_self, ite_true]
        rw [sum_eq_single j]
        · rw [coeff_monomial, Finsupp.single_eq_same]
          rfl
        · intro i _ hij
          rw [coeff_monomial, Finsupp.single_eq_of_ne (by lia : 2 * j + 2 ≠ 2 * i + 2)]
        · intro hnot
          exact (hnot (mem_range.mpr hj)).elim
      · have ho : ¬(k + 1 < 2 * q ∧ Odd (k + 1)) := by
          rintro ⟨hlt, j, he⟩
          apply hj
          exact ⟨j - 1, by lia, by lia⟩
        simp only [ho, ite_false]
        rw [sum_eq_zero, map_zero]
        intro i hi
        have he : 2 * i + 2 ≠ k := fun he ↦ hj ⟨i, mem_range.mp hi, he⟩
        rw [coeff_monomial, Finsupp.single_eq_of_ne he.symm]

/-- Restricting the two scalar structures gives the same homogeneous coefficients
for the physical stage product and the truncated comparison exponential. -/
theorem coeff_comparisonClock_expPartial (H : List A) (q n : ℕ) (hn : n ≤ 2 * q) :
    clockRestrict (A := A)
      ((polynomialExpPartial (X * comparisonClockPolynomial H q) (2 * q)).coeff n) =
      sweepStageCoeff (strangClockStages (-1) H) n := by
  classical
  have hs := strangClockStages_map (sweepPotentialMap (A := A)) (-1) H
  have hlist : (strangClockStages (-1) H).map sweepStageField =
      strangClockFields (clockDerivative A) (-1) (H.map sweepClockPotential) := by
    change strangClockStages (-1) (H.map sweepClockPotential) = _ at hs
    rw [strangClockFields, hs, List.map_map]
    rfl
  rw [sweepStageCoeff, hlist, ← coeff_formalExp_strangClockLogTrunc _ clockDerivative_mul
    _ _ q n hn, coeff_polynomialExpPartial _ (by simp) _ _ hn, coeff_formalExp, coeff_formalExp,
    map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, map_positivePowerCoeff]
  congr 1
  apply positivePowerCoeff_congr
  intro k _ _
  rw [Polynomial.coeff_coe, restrict_coeff_clockPolynomial]

end Coefficients

/-!
## Taylor remainder of the comparison cell

For each step the duration is varied with the generator frozen. The top
derivative on the integration segment has a uniform bound because both the
potential and the differentiated state are finite polynomials in the step.
-/

section Remainder

open FQFP Asymptotics Finset NormedSpace
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

private theorem eval_comparisonClockPolynomial_pow (H : List A) (q k : ℕ) (h : ℂ)
    (v : entireClockAlgebra A) :
    (clockField (clockDerivative A) (-1) (comparisonClockPotential H q h) ^ k) v =
      (clockPolynomialEval h (comparisonClockPolynomial H q ^ k)) v := by
  rw [map_pow, eval_comparisonClockPolynomial]
  exact LinearMap.congr_fun (map_pow clockRestrict (complexClockField (-1)
    (comparisonClockPotential H q h)) k).symm v

/-- Uniform frozen-duration Taylor remainder for the polynomial family of comparison generators. -/
theorem sweepComparisonCell_sub_frozenTaylor_isBigO [NormOneClass A] (H : List A) (q n : ℕ)
    (s : ℝ) :
    (fun h : ℝ ↦ sweepComparisonCell H q s h - ∑ k ∈ range (n + 1),
      ((k.factorial : ℝ)⁻¹ * h ^ k) •
        ((clockPolynomialEval (h : ℂ) (comparisonClockPolynomial H q ^ k)) 1).val (s + h : ℝ))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  let M (h : ℝ) := comparisonClockPotential H q (h : ℂ)
  let W (h : ℝ) := (clockField (clockDerivative A) (-1) (M h) ^ (n + 1)) 1
  let K := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (s - 2) (s + 2)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hM : Continuous (fun p : ℝ × ℝ ↦ (M p.1).val p.2) := by
    change Continuous (fun p : ℝ × ℝ ↦ sweepComparisonGenerator H q p.2 p.1)
    unfold sweepComparisonGenerator
    apply Continuous.add
    · exact ((differentiable_sweepDensity.continuous.comp Complex.continuous_ofReal).comp
        continuous_snd).smul continuous_const
    · apply continuous_finsetSum
      intro i _
      exact ((Complex.continuous_ofReal.comp continuous_fst).pow _).smul
        (((sweepCorrection H _).property.continuous.comp Complex.continuous_ofReal).comp
          continuous_snd)
  have hW : Continuous (fun p : ℝ × ℝ ↦ (W p.1).val p.2) := by
    simpa only [W, M, eval_comparisonClockPolynomial_pow] using
      continuous_clockPolynomialEval_apply (comparisonClockPolynomial H q ^ (n + 1)) 1
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hM.continuousOn
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn hW.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (0, s) ⟨by constructor <;> norm_num,
    by constructor <;> linarith⟩)
  refine IsBigO.of_bound (Real.exp B * D) ?_
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with h hh
  let z := s + h
  let f := clockEvolution (M h) 1 z
  have hdiff : ContDiff ℝ (n + 1 : ℕ) f := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro k _
    rw [show f = _ from rfl, iteratedDeriv_clockEvolution]
    exact fun t ↦ (hasDerivAt_clockEvolution ..).differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc 0 h) : ‖iteratedDeriv (n + 1) f t‖ ≤ Real.exp B * D := by
    rw [show f = _ from rfl, iteratedDeriv_clockEvolution]
    have hmem : h ∈ Set.Icc (-1 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
    have ht' := Set.uIcc_subset_Icc (by constructor <;> norm_num) hmem ht
    have hz : z ∈ Set.Icc (s - 2) (s + 2) := by
      dsimp [z]; constructor <;> linarith [hh.1, hh.2]
    have hzt : z - t ∈ Set.Icc (s - 2) (s + 2) := by
      dsimp [z]; constructor <;> linarith [hh.1, hh.2, ht'.1, ht'.2]
    have hcont := (M h).property.continuous.comp Complex.continuous_ofReal
    have hu := timeOrderedExp_norm_le (fun u : ℝ ↦ (M h).val u) hcont (z - t) z
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ ↦ ‖(M h).val u‖) (C := B) (a := z - t) (b := z) (fun u hu ↦ by
        simpa only [norm_norm] using hB (h, u) ⟨hmem,
          Set.uIcc_subset_Icc hzt hz (Set.uIoc_subset_uIcc hu)⟩)
    rw [Real.norm_eq_abs, sub_sub_cancel] at hi
    have htab : |t| ≤ 1 := abs_le.mpr ht'
    have hU := hu.trans (Real.exp_le_exp.mpr (hi.trans (mul_le_of_le_one_right hB₀ htab)))
    exact (norm_mul_le _ _).trans (mul_le_mul hU (hD (h, z - t) ⟨hmem, hzt⟩) (norm_nonneg _)
      (Real.exp_pos _).le)
  have ht := norm_sub_taylor_zero_le_of_iteratedDeriv_bound f n h hdiff _ hbound
  have he : f h = sweepComparisonCell H q s h := by
    change timeOrderedExp _ (z - h) z * (1 : A) = _
    rw [mul_one, show z - h = s by dsimp [z]; ring, sweepComparisonCell]
    rw [Subsingleton.elim (sweepCellRealAlgebra (A := A)) clockRealAlgebra]
    rfl
  rw [he] at ht
  simpa only [f, z, M, iteratedDeriv_clockEvolution_zero, eval_comparisonClockPolynomial_pow,
    norm_pow, Real.norm_eq_abs] using ht

end Remainder

/-! ## Matching the physical Strang step -/

section Matching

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
    simpa only [← norm_pow, isBigO_norm_left, isBigO_norm_right] using
      isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℝ) hk'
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

end Matching

end TrotterError
