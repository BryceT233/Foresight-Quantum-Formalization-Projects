/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Basic
public import FQFP.Data.Finset.TotalVariation
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Bounded measurements of normal states

Centering an effect about half the identity gives the sharp constant one in the
trace-distance bound, including for events of a finite POVM.
-/

@[expose] public noncomputable section

open ContinuousLinearMap TauCeti.OperatorIdealFamily
open scoped ENNReal InnerProductSpace ComplexOrder

namespace NormalState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex pairing with a bounded operator. -/
def expectationComplex (ρ : NormalState H) (A : H →L[ℂ] H) : ℂ := (A ∘L ρ.op).trace

/-- Real part of the trace pairing. -/
def expectation (ρ : NormalState H) (A : H →L[ℂ] H) : ℝ := (ρ.expectationComplex A).re

/-- Vector states give the usual matrix coefficient. -/
theorem expectationComplex_pure (x : H) (hx : ‖x‖ = 1) (A : H →L[ℂ] H) :
    (pure x hx).expectationComplex A = inner ℂ x (A x) := by
  rw [expectationComplex, pure, InnerProductSpace.comp_rankOne, trace_rankOne]

/-- Measuring an embedded state pulls the observable back by the isometry. -/
theorem expectation_map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : NormalState H) (U : H →ₗᵢ[ℂ] K) (A : K →L[ℂ] K) :
    (ρ.map U).expectation A =
      ρ.expectation (adjoint U.toContinuousLinearMap ∘L A ∘L U.toContinuousLinearMap) := by
  unfold expectation expectationComplex
  change (A ∘L U.toContinuousLinearMap ∘L ρ.op ∘L adjoint U.toContinuousLinearMap).trace.re = _
  rw [← comp_assoc, trace_comp_comm _ (ρ.comp_mem (adjoint U.toContinuousLinearMap)),
    comp_assoc, ← trace_comp_comm _ ρ.traceClass_mem]

/-- Pairing with the identity gives one. -/
@[simp] theorem expectation_one (ρ : NormalState H) : ρ.expectation 1 = 1 := by
  change ρ.op.trace.re = 1
  rw [ρ.trace_one, Complex.one_re]

/-- Additivity in the observable. -/
theorem expectation_add (ρ : NormalState H) (A B : H →L[ℂ] H) :
    ρ.expectation (A + B) = ρ.expectation A + ρ.expectation B := by
  unfold expectation expectationComplex
  rw [add_comp, trace_add (comp_left_mem_finiteSubmodule A ρ.traceClass_mem)
    (comp_left_mem_finiteSubmodule B ρ.traceClass_mem), Complex.add_re]

/-- Subtraction in the observable. -/
theorem expectation_sub (ρ : NormalState H) (A B : H →L[ℂ] H) :
    ρ.expectation (A - B) = ρ.expectation A - ρ.expectation B := by
  rw [eq_sub_iff_add_eq, ← expectation_add, sub_add_cancel]

/-- Positive observables have nonnegative expectation. -/
theorem expectation_nonneg (ρ : NormalState H) {A : H →L[ℂ] H} (ha : 0 ≤ A) :
    0 ≤ ρ.expectation A := by
  obtain ⟨S, rfl⟩ := isPositive_iff_exists_eq_adjoint_comp_self.mp
    (nonneg_iff_isPositive.mp ha)
  unfold expectation expectationComplex
  rw [comp_assoc, trace_comp_comm _ (comp_left_mem_finiteSubmodule S ρ.traceClass_mem),
    comp_assoc, re_trace_of_positive (ρ.positive.conj_adjoint S)]
  exact ENNReal.toReal_nonneg

/-- Expectations respect the operator order. -/
theorem expectation_mono (ρ : NormalState H) {A B : H →L[ℂ] H} (h : A ≤ B) :
    ρ.expectation A ≤ ρ.expectation B := by
  simpa only [expectation_sub, sub_nonneg] using ρ.expectation_nonneg (sub_nonneg.mpr h)

/-- The change of a bounded expectation is controlled by twice the trace distance. -/
theorem abs_expectation_sub_le (ρ σ : NormalState H) (A : H →L[ℂ] H) :
    |ρ.expectation A - σ.expectation A| ≤ ‖A‖ * (2 * ρ.traceDistance σ) := by
  have h := norm_trace_comp_le_of_mem A ((ideal H).sub_mem ρ.traceClass_mem σ.traceClass_mem)
  have hb := (Complex.abs_re_le_norm _).trans h
  rw [comp_sub, trace_sub (comp_left_mem_finiteSubmodule A ρ.traceClass_mem)
    (comp_left_mem_finiteSubmodule A σ.traceClass_mem), Complex.sub_re] at hb
  rw [traceDistance, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hb

/-- A single effect changes by at most the trace distance. -/
theorem abs_effect_sub_le_traceDistance (ρ σ : NormalState H) {A : H →L[ℂ] H}
    (h₀ : 0 ≤ A) (h₁ : A ≤ 1) :
    |ρ.expectation A - σ.expectation A| ≤ ρ.traceDistance σ := by
  have hb : 0 ≤ 1 - A := sub_nonneg.mpr h₁
  have hn : ‖A - (1 - A)‖ ≤ 1 :=
    (CStarAlgebra.norm_sub_le_max_of_nonneg h₀ hb).trans (max_le
      ((CStarAlgebra.norm_le_one_iff_of_nonneg A h₀).mpr h₁)
      ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hb).mpr (sub_le_self _ h₀)))
  have h := (ρ.abs_expectation_sub_le σ (A - (1 - A))).trans
    (mul_le_of_le_one_left (mul_nonneg (by norm_num) (ρ.traceDistance_nonneg σ)) hn)
  simp only [expectation_sub, expectation_one] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- A finite-outcome positive operator valued measure on a Hilbert space. -/
structure POVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Type*) [Fintype ι] where
  /-- Effect for each outcome. -/
  effect : ι → H →L[ℂ] H
  /-- Every effect is positive. -/
  nonneg : ∀ i, 0 ≤ effect i
  /-- The total effect is the identity. -/
  total : ∑ i, effect i = 1

namespace POVM

variable {ι : Type*} [Fintype ι] (M : POVM H ι)

/-- Born probability of an outcome. -/
def probability (ρ : NormalState H) (i : ι) : ℝ := ρ.expectation (M.effect i)

/-- A Born probability is nonnegative. -/
theorem probability_nonneg (ρ : NormalState H) (i : ι) : 0 ≤ M.probability ρ i :=
  ρ.expectation_nonneg (M.nonneg i)

/-- An event is measured by the sum of its effects. -/
theorem sum_probability_eq (ρ : NormalState H) (s : Finset ι) :
    ∑ i ∈ s, M.probability ρ i = ρ.expectation (∑ i ∈ s, M.effect i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectation, expectationComplex]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, expectation_add]; rfl

/-- The probability distribution is normalized. -/
theorem sum_probability (ρ : NormalState H) : ∑ i, M.probability ρ i = 1 := by
  rw [sum_probability_eq, M.total, expectation_one]

/-- An event probability changes by at most the trace distance. -/
theorem abs_sum_probability_sub_le (ρ σ : NormalState H) (s : Finset ι) :
    |∑ i ∈ s, M.probability ρ i - ∑ i ∈ s, M.probability σ i| ≤ ρ.traceDistance σ := by
  rw [sum_probability_eq, sum_probability_eq]
  apply abs_effect_sub_le_traceDistance
  · exact Finset.sum_nonneg fun i _ => M.nonneg i
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ => M.nonneg i).trans_eq M.total

/-- Each individual outcome satisfies the event bound. -/
theorem abs_probability_sub_le (ρ σ : NormalState H) (i : ι) :
    |M.probability ρ i - M.probability σ i| ≤ ρ.traceDistance σ := by
  simpa only [Finset.sum_singleton] using M.abs_sum_probability_sub_le ρ σ {i}

/-- Total variation is bounded without a factor depending on the number of outcomes. -/
theorem sum_abs_probability_sub_div_two_le_traceDistance (ρ σ : NormalState H) :
    (∑ i, |M.probability ρ i - M.probability σ i|) / 2 ≤ ρ.traceDistance σ := by
  exact Finset.sum_abs_sub_div_two_le_of_event_bound
    ((M.sum_probability ρ).trans (M.sum_probability σ).symm)
    (M.abs_sum_probability_sub_le ρ σ)

end POVM

end NormalState
