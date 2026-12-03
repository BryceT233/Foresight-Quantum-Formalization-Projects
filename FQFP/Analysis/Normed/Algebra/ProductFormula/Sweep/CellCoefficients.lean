/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.Polynomial
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.StageTaylor
public import FQFP.RingTheory.PowerSeries.Noncommutative.PolynomialExponential

/-!
# Common coefficients of the comparison cell

Multiplying the comparison generator polynomial by its duration produces precisely
the truncated logarithm. Its finite exponential therefore has the same Taylor
coefficients as the physical product through order twice the comparison order.
-/

@[expose] public noncomputable section

namespace TrotterError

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

end TrotterError
