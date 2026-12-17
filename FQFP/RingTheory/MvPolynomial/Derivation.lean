/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.Dual.Defs
import FQFP.RingTheory.MvPolynomial.Trunc

/-!
# Polynomial derivations and degree bounds

Polynomial vector fields determine derivations through Mathlib's `mkDerivation`.

## Main results

* `MvPolynomial.mkDerivation_eq_sum_pderiv`: the finite-coordinate partial derivative formula.
* `MvPolynomial.mkDerivation_apply_eq_sum_vars`: the corresponding formula over the variables
  occurring in a polynomial, for any index type.
* `MvPolynomial.IsHomogeneous.mkDerivation`: homogeneous degree behavior.
* `MvPolynomial.totalDegree_mkDerivation_le`: the total-degree bound.
* `MvPolynomial.homogeneousComponent_mkDerivation_eq_zero_of_totalDegree_le`: vanishing blocks.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/- `F : σ → MvPolynomial σ R` specifies the polynomial vector field in each coordinate.
`mkDerivation R F` is the unique derivation satisfying `D (X i) = F i`.
`mkDerivationEquiv` already gives a linear equivalence between component data and derivations.
No additional `PolynomialVectorField` or `CarlemanOperator` type is needed.
-/

/-- For finitely many variables, the vector-field derivation is `∑ i, F i ∂ᵢ`.
The proof uses uniqueness of the existing construction. -/
lemma mkDerivation_eq_sum_pderiv [Fintype σ] (F : σ → MvPolynomial σ R) :
    mkDerivation R F = ∑ i, F i • pderiv i := by
  classical
  apply derivation_ext
  intro j
  simp [pderiv_X, Pi.single_apply]

/-- At a polynomial `p`, only variables occurring in `p` contribute to the derivation. -/
lemma mkDerivation_apply_eq_sum_vars (F : σ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    mkDerivation R F p = ∑ i ∈ p.vars, F i * pderiv i p := by
  classical
  calc
    mkDerivation R F p = (∑ i ∈ p.vars, F i • pderiv i) p := by
      apply derivation_eq_of_forall_mem_vars
      intro i hi
      simp [hi, pderiv_X, Pi.single_apply]
    _ = _ := by simp [smul_eq_mul]

/-- Applying `X i * ∂ᵢ` multiplies each coefficient by its exponent at `i`. -/
lemma coeff_X_mul_pderiv (p : MvPolynomial σ R) (i : σ) (d : σ →₀ ℕ) :
    (X i * pderiv i p).coeff d = (d i : R) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [X_mul_pderiv_monomial, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
    by_cases h : d = m <;> simp [coeff_monomial, h]
  | add p q hp hq => simp [mul_add, hp, hq]

/-- Polynomial substitution intertwines two derivations if it does so on the variables. -/
lemma semiconj_aeval_mkDerivation {A : Type*} [CommSemiring A] [Algebra R A]
    (f : σ → A) (F : σ → MvPolynomial σ R) (D : Derivation R A A)
    (h : ∀ i, aeval f (F i) = D (f i)) :
    Function.Semiconj (aeval f) (mkDerivation R F) D := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mkDerivation_X, aeval_X, hp, h]

/- These examples illustrate the existing API without additional wrappers.
`D.toLinearMap.dualMap` acts on the algebraic dual by `ℓ.comp D.toLinearMap`.
This is the algebraic content of linearization. -/

example (F : σ → MvPolynomial σ R) :
    Module.End R (Module.Dual R (MvPolynomial σ R)) :=
  (mkDerivation R F).toLinearMap.dualMap

example (x : σ → R) : Module.Dual R (MvPolynomial σ R) :=
  (aeval x).toLinearMap

example (F : σ → MvPolynomial σ R) (x : σ → R) (p : MvPolynomial σ R) :
    (mkDerivation R F).toLinearMap.dualMap (aeval x).toLinearMap p =
      aeval x (mkDerivation R F p) := rfl

/-! ## Degree behavior of derivations -/

/-- A homogeneous vector field of degree `r` sends positive degree `k + 1` to degree `k + r`.
Successor degrees avoid the degree-zero exception and natural-number subtraction.
Constant polynomials have zero derivative, as in `Derivation.map_algebraMap`.
Related API: `mkDerivation_monomial` and `IsHomogeneous.pderiv`. -/
lemma IsHomogeneous.mkDerivation {F : σ → MvPolynomial σ R}
    {p : MvPolynomial σ R} {k r : ℕ} (hp : p.IsHomogeneous (k + 1))
    (hF : ∀ i, (F i).IsHomogeneous r) :
    (mkDerivation R F p).IsHomogeneous (k + r) := by
  classical
  rw [mkDerivation_apply_eq_sum_vars]
  apply IsHomogeneous.sum
  intro i hi
  simpa [Nat.add_sub_cancel, Nat.add_comm] using (hF i).mul (hp.pderiv (i := i))

/-- A partial derivative lowers the total degree by at least one, with subtraction in `ℕ`. -/
lemma totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro s hs
  have hc := mem_support_iff.mp hs
  rw [coeff_pderiv] at hc
  have h : (s + Finsupp.single i 1).degree ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  simp only [map_add, Finsupp.degree_single] at h
  change s.degree ≤ p.totalDegree - 1
  lia

/-- If each vector-field component has degree at most `d`, the resulting total degree is
bounded by `p.totalDegree + d - 1`. Since `totalDegree 0 = 0`, this includes zero and constants. -/
lemma totalDegree_mkDerivation_le (F : σ → MvPolynomial σ R) (d : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ d) (p : MvPolynomial σ R) :
    (mkDerivation R F p).totalDegree ≤ p.totalDegree + d - 1 := by
  classical
  rw [mkDerivation_apply_eq_sum_vars]
  apply totalDegree_finsetSum_le
  intro i hi
  have hp := (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)).trans_le
    (degreeOf_le_totalDegree p i)
  have hmul := totalDegree_mul (F i) (pderiv i p)
  have hFi := hF i
  have hpi := totalDegree_pderiv_le i p
  lia

/-- For a homogeneous vector field of degree `r`, only the degree block
`k + 1 → k + r` can be nonzero. -/
lemma homogeneousComponent_mkDerivation_eq_zero
    (F : σ → MvPolynomial σ R) (k r m : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous r) (hm : m ≠ k + r)
    (p : MvPolynomial σ R) :
    homogeneousComponent m (mkDerivation R F (homogeneousComponent (k + 1) p)) = 0 := by
  have h := (homogeneousComponent_isHomogeneous (k + 1) p).mkDerivation hF
  simpa [hm] using homogeneousComponent_of_mem (m := m) h

/-- A vector field of degree at most `d` sends the degree-`k + 1` block into degrees
from `k` through `k + d`. -/
lemma homogeneousComponent_mkDerivation_eq_zero_of_totalDegree_le
    (F : σ → MvPolynomial σ R) {d : ℕ} (hF : ∀ i, (F i).totalDegree ≤ d)
    (k m : ℕ) (hm : m < k ∨ k + d < m) (p : MvPolynomial σ R) :
    homogeneousComponent m (mkDerivation R F (homogeneousComponent (k + 1) p)) = 0 := by
  classical
  have hD : mkDerivation R F =
      ∑ r ∈ Finset.range (d + 1), mkDerivation R (fun i => homogeneousComponent r (F i)) := by
    change mkDerivationEquiv R F =
      ∑ r ∈ Finset.range (d + 1), mkDerivationEquiv R (fun i ↦ homogeneousComponent r (F i))
    rw [← map_sum]
    congr 1
    funext i
    simpa only [Finset.sum_apply, truncTotal, LinearMap.sum_apply] using
      ((truncTotal_eq_self_iff (d + 1) (Nat.succ_ne_zero d) (F i)).2
        (Nat.lt_succ_of_le (hF i))).symm
  rw [hD]
  simp only [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
    LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  apply homogeneousComponent_mkDerivation_eq_zero _ k r m
  · intro i
    exact homogeneousComponent_isHomogeneous r (F i)
  · have hr' := Finset.mem_range.mp hr
    lia

/-- A quadratic vector field couples only three adjacent degree blocks. Constants have zero
derivative. This describes the observable operator, whose dual gives the block structure of the
Carleman state. -/
lemma homogeneousComponent_mkDerivation_quadratic_eq_zero
    (F : σ → MvPolynomial σ R) (hF : ∀ i, (F i).totalDegree ≤ 2)
    (k m : ℕ) (hm : m + 1 < k ∨ k + 1 < m) (p : MvPolynomial σ R) :
    homogeneousComponent m (mkDerivation R F (homogeneousComponent k p)) = 0 := by
  cases k with
  | zero => simp [homogeneousComponent_zero]
  | succ k =>
    exact homogeneousComponent_mkDerivation_eq_zero_of_totalDegree_le F hF k m (by lia) p

end MvPolynomial
