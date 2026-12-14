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
  have hc : constantCoeff (P : PowerSeries A) = 0 := by
    simpa only [Polynomial.constantCoeff_coe] using hP
  rw [polynomialExpPartial, Polynomial.finsetSum_coeff, coeff_formalExp_of_constantCoeff_zero hc]
  simp only [AddMonoidAlgebra.coeff_smul_apply, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro i _ hi
  rw [mem_range] at hi
  rw [← Polynomial.coeff_coe, Polynomial.coe_pow,
    coeff_pow_eq_zero_of_constantCoeff_zero hc (show n < i by lia), smul_zero]

end FQFP
