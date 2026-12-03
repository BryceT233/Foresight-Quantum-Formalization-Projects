/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.ODE.TimeOrderedExp
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Time-ordered conjugation

Conjugation by a time-ordered exponential is the time-ordered evolution of the
commutator action on the ambient Banach algebra.
-/

@[expose] public section

namespace TrotterError

open ContinuousLinearMap
attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The commutator action as a continuous linear map into bounded real-linear endomorphisms. -/
noncomputable def commutatorAction : A →L[ℝ] A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip

/-- Evaluating the bounded action gives the associative-ring commutator. -/
@[simp] lemma commutatorAction_apply (a x : A) :
    commutatorAction a x = ⁅a, x⁆ := rfl

open scoped RealScalar in
private lemma timeOrderedExp_hasDerivAt_real [CompleteSpace A]
    (G : ℝ → A) (hG : Continuous G) (a b : ℝ) :
    HasDerivAt (fun t => timeOrderedExp G a t) (G b * timeOrderedExp G a b) b := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  exact timeOrderedExp_hasDerivAt G hG a b

open scoped RealScalar in
/-- The time-ordered evolution of the commutator action implements conjugation. -/
lemma timeOrderedExp_commutatorAction_apply [CompleteSpace A] (G : ℝ → A)
    (hG : Continuous G) (a b : ℝ) (X : A) :
    timeOrderedExp (fun t => commutatorAction (G t)) a b X =
      timeOrderedExp G a b * X * timeOrderedExp G b a := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  let C (t : ℝ) : A →L[ℝ] A :=
    mulLeftRight ℝ A (timeOrderedExp G a t) (timeOrderedExp G t a)
  have hc : ∀ t, HasDerivAt C (commutatorAction (G t) * C t) t := by
    intro t
    have hu := timeOrderedExp_hasDerivAt G hG a t
    have hv := timeOrderedExp_hasDerivAt_lower G hG t a
    have hh := ((mulLeftRight ℝ A).hasFDerivAt_of_bilinear hu.hasFDerivAt
      hv.hasFDerivAt).hasDerivAt
    convert hh using 1
    ext x
    simp only [C, add_apply, mul_apply_eq_comp, compL_apply, comp_apply, commutatorAction_apply,
      precompR_apply, precompL_apply, toSpanSingleton_apply, one_smul, mulLeftRight_apply,
      Ring.lie_def]
    noncomm_ring
  let D (t : ℝ) := commutatorAction (G t)
  have hD : Continuous D := commutatorAction.continuous.comp hG
  have heq : timeOrderedExp D a = C :=
    ode_solution_unique D hD (timeOrderedExp_hasDerivAt_real D hD a) hc a (by
        ext x
        simp [C, timeOrderedExp_initial])
  change timeOrderedExp D a b X = _
  rw [congrFun heq b]
  exact mulLeftRight_apply _ _ _ _ _

open scoped RealScalar in
private lemma continuous_dysonTerm_real [CompleteSpace A]
    (G : ℝ → A) (hG : Continuous G) (a : ℝ) (n : ℕ) :
    Continuous (dysonTerm G a n) := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  exact continuous_dysonTerm G hG a n

open scoped RealScalar in
private lemma summable_dysonTerm_real [CompleteSpace A]
    (G : ℝ → A) (hG : Continuous G) (a b : ℝ) :
    Summable (fun n => dysonTerm G a n b) := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  exact summable_dysonTerm_abs G hG a b

/-- Evaluating a Dyson term for an endomorphism-valued generator moves evaluation inside
the last integral. -/
lemma dysonTerm_succ_apply [CompleteSpace A] (G : ℝ → A →L[ℝ] A) (hG : Continuous G)
    (a t : ℝ) (n : ℕ) (X : A) :
    dysonTerm G a (n + 1) t X = ∫ s in a..t, G s (dysonTerm G a n s X) := by
  have hc := continuous_dysonTerm_real G hG a n
  rw [dysonTerm]
  exact intervalIntegral_apply (φ := fun s => G s * dysonTerm G a n s)
    ((hG.mul hc).intervalIntegrable a t) X

/-- Conjugation is the sum of the evaluated Dyson terms of the commutator action. -/
lemma hasSum_dysonTerm_commutatorAction [CompleteSpace A]
    (G : ℝ → A) (hG : Continuous G) (a b : ℝ) (X : A) :
    HasSum (fun n => dysonTerm (fun t => commutatorAction (G t)) a n b X)
      (timeOrderedExp G a b * X * timeOrderedExp G b a) := by
  rw [← timeOrderedExp_commutatorAction_apply G hG a b X]
  let D (t : ℝ) := commutatorAction (G t)
  have hD : Continuous D := commutatorAction.continuous.comp hG
  exact ((summable_dysonTerm_real D hD a b).hasSum.mapL (ContinuousLinearMap.apply ℝ _ X))

open scoped RealScalar in
/-- The constant-generator Dyson term in the ambient real Banach algebra. -/
lemma dysonTerm_const_real [CompleteSpace A] (G : A) (a : ℝ) (n : ℕ) (b : ℝ) :
    dysonTerm (fun _ => G) a n b = ((b - a) ^ n / n.factorial) • G ^ n := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  rw [dysonTerm_const G a n b, smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

open scoped RealScalar in
/-- A constant generator gives the ordinary exponential in the ambient real Banach algebra. -/
lemma timeOrderedExp_const_real [CompleteSpace A] (G : A) (a b : ℝ) :
    timeOrderedExp (fun _ => G) a b = NormedSpace.exp ((b - a) • G) := by
  cases ‹NormedAlgebra ℝ A› using NormedAlgebra.real_induction
  exact timeOrderedExp_const G a b

end TrotterError
