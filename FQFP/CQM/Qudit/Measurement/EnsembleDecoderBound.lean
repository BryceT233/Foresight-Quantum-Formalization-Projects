/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PrettyGoodDiscrimination.lean: prettyGoodMeasurement_bornProb_some_sq_le
becomes prettyGood_confusion_sq_le for joint probabilities with arbitrary priors. We prove
the bound by completing a square in a trace pairing with the mixture, then use the same
pairing to compare average success with other measurements.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.EnsembleDecoder
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Comparing square-root decoding with arbitrary measurements

For an average state `ρ`, pair two effects by the real trace of `A √ρ B √ρ`.
In this pairing the decoder effect for label `i` represents the functional
`A ↦ pᵢ tr(A ρᵢ)`. Completing a square and summing over labels bounds the square
of any competing success probability by the decoder's success probability.
-/

open scoped ComplexOrder

namespace Qudit.Ensemble

variable {H : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

private noncomputable def pairing (ρ : Density H) (A B : Operator H) : ℝ :=
  (A * (ρ.op.sqrt * B * ρ.op.sqrt)).trace.re

private lemma pairing_comm (ρ : Density H) (A B : Operator H) :
    pairing ρ A B = pairing ρ B A := by
  unfold pairing Operator.trace
  rw [mul_assoc ρ.op.sqrt B, ← mul_assoc A, mul_assoc ρ.op.sqrt A, ← mul_assoc B,
    LinearMap.trace_mul_comm]

private lemma pairing_nonneg (ρ : Density H) {A : Operator H} (hA : IsSelfAdjoint A) :
    0 ≤ pairing ρ A A := by
  have hp := LinearMap.nonneg_iff_isPositive.mp (hA.conjugate_nonneg
    (LinearMap.nonneg_iff_isPositive.mpr ρ.op.sqrt_positive))
  unfold pairing
  rw [← mul_assoc, ← mul_assoc]
  exact hp.re_trace_mul_nonneg ρ.op.sqrt_positive

private lemma pairing_le_expectation (ρ : Density H) {A : Operator H} (hA : 0 ≤ A) (h₁ : A ≤ 1) :
    pairing ρ A A ≤ ρ.expectation A := by
  have h := star_left_conjugate_le_conjugate h₁ ρ.op.sqrt
  rw [LinearMap.star_eq_adjoint, Operator.adjoint_sqrt, mul_one, ρ.op.sqrt_mul_sqrt ρ.positive] at h
  exact Complex.re_le_re ((LinearMap.nonneg_iff_isPositive.mp hA).trace_mul_le_trace_mul_left h)

private lemma pairing_bound (ρ : Density H) {A B : Operator H} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (t : ℝ) :
    2 * t * pairing ρ A B ≤ pairing ρ B B + t ^ 2 * pairing ρ A A := by
  have hs : IsSelfAdjoint (B - t • A) := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_trivial t, hA.isSelfAdjoint.star_eq,
      hB.isSelfAdjoint.star_eq]
  have h := pairing_nonneg ρ hs
  have hexp : pairing ρ (B - t • A) (B - t • A) =
      pairing ρ B B - t * pairing ρ B A - (t * pairing ρ A B - t ^ 2 * pairing ρ A A) := by
    simp [pairing, Operator.trace, sub_mul, mul_sub]
    ring
  rw [hexp, pairing_comm ρ B A] at h
  linarith only [h]

private lemma pairing_prettyGood (e : Ensemble H ι) (A : Operator H) (i : ι) :
    pairing e.mix A (e.prettyGood.op (some i)) = e.weight i * (e.state i).expectation A := by
  unfold pairing
  rw [e.sqrt_mul_prettyGood_mul_sqrt, mul_smul_comm, ← smul_mul_assoc]
  exact (e.state i).expectation_smul (e.weight i) A

/-- Measuring the average state recovers the full prior distribution on the labels. -/
public theorem probability_prettyGood_mix (e : Ensemble H ι) (i : ι) :
    e.prettyGood.probability e.mix (some i) = e.weight i := by
  have h := pairing_prettyGood e 1 i
  rw [pairing_comm, Density.expectation_one, mul_one] at h
  unfold pairing at h
  rwa [mul_one, e.mix.op.sqrt_mul_sqrt e.mix.positive] at h

/-- The square of each off-diagonal joint probability is bounded by the product of the
two diagonal joint probabilities. The estimate also holds for zero priors. -/
public theorem prettyGood_confusion_sq_le (e : Ensemble H ι) (i j : ι) :
    (e.weight i * e.prettyGood.probability (e.state i) (some j)) ^ 2 ≤
      e.weight i * e.prettyGood.probability (e.state i) (some i) *
        (e.weight j * e.prettyGood.probability (e.state j) (some j)) := by
  let E (k : ι) := e.prettyGood.op (some k)
  have hd := discrim_le_zero (a := pairing e.mix (E j) (E j))
    (b := -2 * pairing e.mix (E j) (E i)) (c := pairing e.mix (E i) (E i)) fun t => by
      linarith only [pairing_bound e.mix (e.prettyGood.op_nonneg (some j))
        (e.prettyGood.op_nonneg (some i)) t]
  simp only [discrim, E, pairing_prettyGood] at hd
  unfold POVM.probability
  linarith only [hd]

/-- Single-label comparison with any test. The penalty uses its acceptance probability
on the entire mixture, including all the competing labels. -/
public theorem prettyGood_test_bound (e : Ensemble H ι) (i : ι) {A : Operator H}
    (hA : 0 ≤ A) (h₁ : A ≤ 1) (t : ℝ) :
    2 * t * (e.weight i * (e.state i).expectation A) ≤
      e.weight i * e.prettyGood.probability (e.state i) (some i) +
        t ^ 2 * e.mix.expectation A := by
  have h := (pairing_bound e.mix hA (e.prettyGood.op_nonneg (some i)) t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pairing_le_expectation e.mix hA h₁)
      (sq_nonneg t)))
  rwa [pairing_prettyGood, pairing_prettyGood] at h

/-- For each input separately, the decoder succeeds at least as often as sampling
a label from the prior distribution without measuring the state. -/
public theorem weight_le_prettyGood_probability (e : Ensemble H ι) (i : ι) :
    e.weight i ≤ e.prettyGood.probability (e.state i) (some i) := by
  rcases (e.weight_nonneg i).eq_or_lt with hz | hp
  · rw [← hz]
    exact POVM.probability_nonneg ..
  have h := e.prettyGood_test_bound i zero_le_one le_rfl (e.weight i)
  rw [Density.expectation_one, Density.expectation_one] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

/-- Average success when the correct output on input `i` is `some i`.
Every other outcome, including `none`, counts as an error. -/
@[expose] public noncomputable def successProbability (e : Ensemble H ι) (M : POVM H (Option ι)) :
    ℝ := ∑ i, e.weight i * M.probability (e.state i) (some i)

/-- The square-root decoder achieves at least the square of any competitor's average
success. The embedding selects distinct correct outcomes and permits extra outcomes. -/
public theorem success_sq_le_prettyGood (e : Ensemble H ι) (M : POVM H κ) (f : ι ↪ κ) :
    (∑ i, e.weight i * M.probability (e.state i) (f i)) ^ 2 ≤
      e.successProbability e.prettyGood := by
  let p := ∑ i, e.weight i * M.probability (e.state i) (f i)
  have hsum : ∑ i, M.probability e.mix (f i) ≤ 1 := by
    rw [← Finset.sum_map, ← M.sum_probability e.mix]
    exact Finset.sum_le_univ_sum_of_nonneg (M.probability_nonneg _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    e.prettyGood_test_bound i (M.op_nonneg (f i)) (M.op_le_one _) p
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change 2 * p * p ≤ e.successProbability e.prettyGood +
    p ^ 2 * ∑ i, M.probability e.mix (f i) at h
  change p ^ 2 ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hsum (sq_nonneg p)]

/-- The average error of the square-root decoder is at most twice that of any
decoder with an optional inconclusive outcome. -/
public theorem prettyGood_error_le_twice (e : Ensemble H ι) (M : POVM H (Option ι)) :
    1 - e.successProbability e.prettyGood ≤ 2 * (1 - e.successProbability M) := by
  have h : e.successProbability M ^ 2 ≤ e.successProbability e.prettyGood :=
    e.success_sq_le_prettyGood M ⟨some, Option.some_injective _⟩
  linarith only [h, sq_nonneg (1 - e.successProbability M)]

end Qudit.Ensemble
