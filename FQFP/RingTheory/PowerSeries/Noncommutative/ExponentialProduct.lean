/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.ExponentialCurve
public import FQFP.RingTheory.PowerSeries.Noncommutative.Coefficients

/-!
# Compatibility of list and exponential product coefficients

Associativity of formal series multiplication identifies the right-associated
list convention with the left-associated triple convolution in every degree.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries

/-- The list and pair exponential coefficient conventions agree in every degree. -/
theorem expListTerm_pair {A : Type*} [Ring A] [Algebra ℚ A] (a b : A) (n : ℕ) :
    expListTerm [a, b] n = expMulTerm a b n := by
  simp only [← coeff_expListSeries, expListSeries_eq_prod, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, coeff_mul, coeff_exponentialCurve, expMulTerm]

/-- The list and triple exponential coefficient conventions agree in every degree. -/
theorem expListTerm_triple {A : Type*} [Ring A] [Algebra ℚ A] (a b c : A) (n : ℕ) :
    expListTerm [a, b, c] n = expMulMulTerm a b c n := by
  simp only [← coeff_expListSeries, expListSeries_eq_prod, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, coeff_mul, coeff_exponentialCurve,
    expMulMulTerm, expMulTerm]

end FQFP
