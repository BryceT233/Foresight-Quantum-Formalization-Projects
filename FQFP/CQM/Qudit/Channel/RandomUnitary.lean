/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite mixtures of unitary conjugations

Randomly selecting a unitary with nonnegative, normalized weights defines a
channel with Kraus operators obtained by scaling each unitary by the square root
of its weight.
-/

@[expose] public section

open scoped BigOperators

namespace Qudit.QuantumChannel

noncomputable section

variable {H : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The channel induced by a unitary operator. -/
def ofUnitary (U : unitary (Operator H)) : QuantumChannel H H where
  toSuperoperator := Superoperator.conjugate U.val
  completelyPositive := Superoperator.isCompletelyPositive_conjugate _
  tracePreserving := Superoperator.isTracePreserving_conjugate _
    (Unitary.star_mul_self_of_mem U.property)

/-- Taking a unitary power gives the corresponding power under channel composition. -/
lemma toSuperoperator_ofUnitary_pow (U : unitary (Operator H)) (n : ℕ) :
    (ofUnitary (U ^ n)).toSuperoperator = (ofUnitary U).toSuperoperator ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Superoperator.conjugate_id H
  | succ n ih =>
    rw [pow_succ', pow_succ', ← ih]
    exact Superoperator.conjugate_comp (U ^ n).val U.val

private lemma sqrt_weight_mul (p : ℝ) (hp : 0 ≤ p) :
    (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hp

/-- The square-root weighted Kraus operators of a unitary family are normalized. -/
lemma randomUnitary_kraus_normalized (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) :
    ∑ i, (((Real.sqrt (p i) : ℂ) • (U i).val).adjoint ∘ₗ
      ((Real.sqrt (p i) : ℂ) • (U i).val)) = 1 := by
  have h (i : ι) : (((Real.sqrt (p i) : ℂ) • (U i).val).adjoint ∘ₗ
      ((Real.sqrt (p i) : ℂ) • (U i).val)) = (p i : ℂ) • (1 : Operator H) := by
    rw [← LinearMap.star_eq_adjoint, star_smul, LinearMap.star_eq_adjoint,
      Complex.star_def, Complex.conj_ofReal, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, sqrt_weight_mul _ (hp i)]
    exact congrArg ((p i : ℂ) • ·) (Unitary.star_mul_self_of_mem (U i).property)
  simp_rw [h, ← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

/-- A random unitary channel with finitely many outcomes. -/
def randomUnitaryOfDistribution (p : Convexity.StdSimplex ℝ ι)
    (U : ι → unitary (Operator H)) : QuantumChannel H H :=
  ofKraus (fun i => (Real.sqrt (p.weights i) : ℂ) • (U i).val)
    (randomUnitary_kraus_normalized p.weights p.weights_nonneg p.total_of_fintype U)

/-- The underlying superoperator is the weighted sum of the unitary conjugations. -/
lemma toSuperoperator_randomUnitaryOfDistribution (p : Convexity.StdSimplex ℝ ι)
    (U : ι → unitary (Operator H)) :
    (randomUnitaryOfDistribution p U).toSuperoperator =
      ∑ i, (p.weights i : ℂ) • (ofUnitary (U i)).toSuperoperator := by
  ext X : 1
  rw [show (randomUnitaryOfDistribution p U).toSuperoperator X = _ from
    Superoperator.kraus_apply _ _,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (p.weights i : ℂ) • ((U i).val ∘ₗ X ∘ₗ (U i).val.adjoint)
  simp only [← LinearMap.star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, sqrt_weight_mul _ (p.weights_nonneg i)]

/-- Independent choices in two stages give the product weights on ordered branches. -/
lemma toSuperoperator_comp_randomUnitaryOfDistribution
    (p : Convexity.StdSimplex ℝ ι) (U : ι → unitary (Operator H))
    (q : Convexity.StdSimplex ℝ κ) (V : κ → unitary (Operator H)) :
    ((randomUnitaryOfDistribution q V).comp (randomUnitaryOfDistribution p U)).toSuperoperator =
      ∑ j, ∑ i, ((q.weights j * p.weights i : ℝ) : ℂ) •
        (ofUnitary (V j * U i)).toSuperoperator := by
  change (randomUnitaryOfDistribution q V).toSuperoperator *
    (randomUnitaryOfDistribution p U).toSuperoperator = _
  simp only [toSuperoperator_randomUnitaryOfDistribution, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]
  exact congrArg (_ • ·) (Superoperator.conjugate_comp (U i).val (V j).val).symm

/-- A random unitary channel with finitely many outcomes. -/
def randomUnitary (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) : QuantumChannel H H :=
  randomUnitaryOfDistribution (.ofWeights p hp hs) U

/-- The underlying superoperator is the weighted sum of the unitary conjugations. -/
lemma toSuperoperator_randomUnitary (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : ι → unitary (Operator H)) :
    (randomUnitary p hp hs U).toSuperoperator =
      ∑ i, (p i : ℂ) • (ofUnitary (U i)).toSuperoperator :=
  toSuperoperator_randomUnitaryOfDistribution (.ofWeights p hp hs) U

/-- Independent choices in two stages give the product weights on ordered branches. -/
lemma toSuperoperator_comp_randomUnitary
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (U : ι → unitary (Operator H))
    (q : κ → ℝ) (hq : ∀ j, 0 ≤ q j) (ht : ∑ j, q j = 1) (V : κ → unitary (Operator H)) :
    ((randomUnitary q hq ht V).comp (randomUnitary p hp hs U)).toSuperoperator =
      ∑ j, ∑ i, ((q j * p i : ℝ) : ℂ) • (ofUnitary (V j * U i)).toSuperoperator :=
  toSuperoperator_comp_randomUnitaryOfDistribution (.ofWeights p hp hs) U (.ofWeights q hq ht) V

end

end Qudit.QuantumChannel
