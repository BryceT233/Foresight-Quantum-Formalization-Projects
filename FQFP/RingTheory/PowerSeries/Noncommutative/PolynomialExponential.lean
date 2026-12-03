/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.FormalExpLog
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Finite exponential polynomials

For a polynomial with zero constant term, truncating the exponential in the
number of products leaves all coefficients through the truncation order intact.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries Finset

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Taylor polynomial of the exponential applied to an operator-valued polynomial. -/
def polynomialExpPartial (P : Polynomial A) (N : ℕ) : Polynomial A :=
  ∑ j ∈ range (N + 1), (j.factorial : ℚ)⁻¹ • P ^ j

/-- At every degree up to the cutoff the finite exponential has the same coefficient
as the formal exponential. -/
theorem coeff_polynomialExpPartial (P : Polynomial A) (hP : P.coeff 0 = 0)
    (N n : ℕ) (hn : n ≤ N) :
    (polynomialExpPartial P N).coeff n = PowerSeries.coeff n (formalExp (P : PowerSeries A)) := by
  let Q : PowerSeries A := P
  have hc : constantCoeff Q = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show Q = (P : PowerSeries A) from rfl,
      Polynomial.coeff_coe, hP]
  have he (k : ℕ) : (P ^ k).coeff n = positivePowerCoeff (fun i ↦ coeff i Q) k n := by
    rw [← coeff_positiveSeries_pow, positiveSeries_coeff Q hc]
    rw [show Q = (P : PowerSeries A) from rfl, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [polynomialExpPartial, Polynomial.finsetSum_coeff, coeff_formalExp]
  simp only [AddMonoidAlgebra.coeff_smul_apply, he]
  symm
  apply sum_subset (range_mono (by lia : n + 1 ≤ N + 1))
  intro i _ hi
  rw [positivePowerCoeff_eq_zero_of_lt _ _ _ (by have := mem_range.not.mp hi; lia), smul_zero]

end FQFP
