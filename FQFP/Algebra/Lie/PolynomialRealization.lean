/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.Polynomial
public import FQFP.Algebra.Polynomial.Module.Polynomial

/-!
# Lie bracket and polynomial realization

The coefficient algebra may be noncommutative; the finite Lie convolution realizes its commutator.

## Main results

* `PolynomialModule.toPolynomial_lieBracket`: realization respects the Lie bracket.
-/

@[expose] public noncomputable section

namespace PolynomialModule

variable {A : Type*} [Ring A] [Algebra ℚ A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The finite Lie convolution is the commutator of polynomial realizations. -/
theorem toPolynomial_lieBracket (p q : PolynomialModule ℚ A) :
    toPolynomial (lieBracket p q) = ⁅toPolynomial p, toPolynomial q⁆ := by
  refine map_lieBracket_of_single toPolynomial (LieAlgebra.ad ℚ (Polynomial A)).toLinearMap
    ?_ p q
  intro i j a b
  simp [Ring.lie_def, Polynomial.monomial_mul_monomial, add_comm]

end PolynomialModule
