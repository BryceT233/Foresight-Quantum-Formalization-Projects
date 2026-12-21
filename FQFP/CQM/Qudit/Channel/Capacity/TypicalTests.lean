/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.VonNeumann.ProductEnsemble
public import FQFP.CQM.Qudit.Entropy.Holevo
public import FQFP.CQM.Qudit.Measurement.PrettyGood
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Tests for independent preparations

First restrict to the typical subspace of the mixture, then test the typical
subspace of the proposed word. Reject a proposal outright if its entropy exceeds
the mean by more than the chosen width. This keeps the dimension bound uniform
without requiring a common eigenbasis for the different output states.
-/

open scoped ComplexOrder

namespace Qudit

variable {H : Qudit}

namespace Density

/-- On the typical subspace, a positive test costs at most its trace times
the largest allowed eigenvalue of the state. -/
public lemma expectation_compressed_le (ρ : Density H) (d : ℝ) {Q : Operator H}
    (hQ : 0 ≤ Q) :
    let P := ρ.typicalProjection d
    ρ.expectation (star P * Q * P) ≤ Real.exp (-ρ.vonNeumannEntropy + d) * Q.trace.re := by
  intro P
  rw [expectation_eq_sum_eigenvalue_mul_re_inner, Operator.trace,
    LinearMap.trace_eq_sum_inner _ ρ.eigenbasis, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hn := (LinearMap.nonneg_iff_isPositive.mp hQ).re_inner_nonneg_right (ρ.eigenbasis i)
  change ρ.eigenvalue i * (inner ℂ (ρ.eigenbasis i)
    (P.adjoint (Q (P (ρ.eigenbasis i))))).re ≤ _
  rw [LinearMap.adjoint_inner_right]
  dsimp only [P]
  rw [typicalProjection_apply_eigenbasis]
  by_cases hi : i ∈ ρ.typicalIndices d
  · rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_right (ρ.eigenvalue_le_of_mem_typicalIndices hi) hn
  · rw [ite_eq_right hi, inner_zero_left, Complex.zero_re, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le hn

lemma re_trace_typicalProjection (ρ : Density H) (d : ℝ) :
    (ρ.typicalProjection d).trace.re = ((ρ.typicalIndices d).card : ℝ) := by
  rw [Operator.trace, LinearMap.trace_eq_sum_inner _ ρ.eigenbasis, Complex.re_sum]
  simp [typicalProjection_apply_eigenbasis, apply_ite]

/-- A sequential test misses with probability bounded by the two individual losses. -/
public lemma one_sub_expectation_compressed_le (ρ : Density H) {P Q : Operator H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    1 - ρ.expectation (star P * Q * P) ≤
      3 * (1 - ρ.expectation P) + 2 * (1 - ρ.expectation Q) := by
  have hPP : P * P = P := hP.isIdempotentElem
  have hp := ρ.expectation_conjugate_le (sub_nonneg.mpr hQ.le_one) P
  have hm := ρ.expectation_mono
    (star_left_conjugate_le_conjugate (sub_le_self (1 : Operator H) hQ.nonneg) (P - 1))
  have he : star (P - 1) * 1 * (P - 1) = 1 - P := by
    rw [star_sub, star_one, hP.isSelfAdjoint.star_eq, mul_one, sub_mul, mul_sub,
      hPP, mul_one, one_mul, sub_self, zero_sub, neg_sub]
  rw [he, expectation_sub, expectation_one] at hm
  rw [mul_sub, mul_one, sub_mul, hP.isSelfAdjoint.star_eq, hPP, expectation_sub,
    expectation_sub, expectation_one] at hp
  rw [hP.isSelfAdjoint.star_eq]
  linarith only [hm, hp]

private noncomputable def wordTest (σ ρ : Density H) (m d : ℝ) : Operator H :=
  let P := σ.typicalProjection d
  if ρ.vonNeumannEntropy ≤ m + d then star P * ρ.typicalProjection d * P else 0

private lemma wordTest_bounds (σ ρ : Density H) (m d : ℝ) :
    0 ≤ σ.wordTest ρ m d ∧ σ.wordTest ρ m d ≤ 1 := by
  have hP := σ.isStarProjection_typicalProjection d
  have hQ := ρ.isStarProjection_typicalProjection d
  simp only [wordTest]
  split
  · refine ⟨star_left_conjugate_nonneg hQ.nonneg _, ?_⟩
    refine (star_left_conjugate_le_conjugate hQ.le_one _).trans ?_
    rw [mul_one, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    exact hP.le_one
  · exact ⟨le_rfl, zero_le_one⟩

private lemma wordTest_false (σ ρ : Density H) (m d : ℝ) :
    σ.expectation (σ.wordTest ρ m d) ≤ Real.exp (-σ.vonNeumannEntropy + m + 3 * d) := by
  simp only [wordTest]
  split
  next h =>
    refine (σ.expectation_compressed_le d (ρ.isStarProjection_typicalProjection d).nonneg).trans ?_
    rw [re_trace_typicalProjection]
    apply (mul_le_mul_of_nonneg_left (ρ.card_typicalIndices_le d) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  next => simpa [expectation, expectationComplex, Operator.trace] using
    (Real.exp_pos (-σ.vonNeumannEntropy + m + 3 * d)).le

private lemma wordTest_miss (σ ρ : Density H) (m : ℝ) {d : ℝ} (hd : 0 < d) :
    1 - ρ.expectation (σ.wordTest ρ m d) ≤
      3 * (1 - ρ.expectation (σ.typicalProjection d)) +
        2 * ((ρ.entropyVariance + (ρ.vonNeumannEntropy - m) ^ 2) / d ^ 2) := by
  have hP := σ.isStarProjection_typicalProjection d
  have hQ := ρ.isStarProjection_typicalProjection d
  simp only [wordTest]
  split
  next =>
    refine (ρ.one_sub_expectation_compressed_le hP hQ).trans ?_
    gcongr
    rw [expectation_typicalProjection]
    exact (ρ.one_sub_typical_weight_le hd).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  next h =>
    have hlarge : 1 ≤ (ρ.entropyVariance + (ρ.vonNeumannEntropy - m) ^ 2) / d ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hd), one_mul]
      exact (pow_le_pow_left₀ hd.le (by linarith : d ≤ ρ.vonNeumannEntropy - m) 2).trans
        (le_add_of_nonneg_left ρ.entropyVariance_nonneg)
    have hle := ρ.expectation_mono hP.le_one
    rw [expectation_one] at hle
    have hz : ρ.expectation 0 = 0 := by simp [expectation, expectationComplex, Operator.trace]
    rw [hz]
    linarith only [hle, hlarge]

end Density

namespace Ensemble

variable {α : Type*} [Fintype α] (e : Ensemble H α)

private lemma sum_miss (σ : Ensemble H α) (m : ℝ) {d : ℝ} (hd : 0 < d) :
    ∑ a, σ.weight a * (1 - (σ.state a).expectation (σ.mix.wordTest (σ.state a) m d)) ≤
      (3 * σ.mix.entropyVariance +
        2 * ∑ a, σ.weight a * ((σ.state a).entropyVariance +
          ((σ.state a).vonNeumannEntropy - m) ^ 2)) / d ^ 2 := by
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (σ.mix.wordTest_miss (σ.state a) m hd) (σ.weight_nonneg a)).trans ?_
  have hp := σ.mix.one_sub_typical_weight_le hd
  rw [← Density.expectation_typicalProjection, expectation_mix] at hp
  simp only [mul_add, mul_left_comm (σ.weight _) (3 : ℝ),
    mul_left_comm (σ.weight _) (2 : ℝ), mul_div_assoc', mul_sub, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, σ.sum_weight, one_mul]
  conv_rhs => rw [add_div, mul_div_assoc]
  linarith only [hp]

/-- At each positive block length there are tests with small average missed detection
and exponentially small false acceptance against the mixture, uniformly in the word. -/
public theorem exists_iid_tests {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : (Fin n → α) → Operator (tensorCopies H n),
      (∀ w, 0 ≤ A w) ∧ (∀ w, A w ≤ 1) ∧
      (∀ w, (e.iid n).mix.expectation (A w) ≤ Real.exp (-(n : ℝ) * (e.holevoChi - 3 * ε))) ∧
      ∑ w, (e.iid n).weight w * (1 - ((e.iid n).state w).expectation (A w)) ≤
        (3 * e.mix.entropyVariance + 2 * e.conditionalEntropyVariance) / (n * ε ^ 2) := by
  let μ := ∑ a, e.weight a * (e.state a).vonNeumannEntropy
  let σ := e.iid n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := fun w => σ.mix.wordTest_bounds (σ.state w) (n * μ) (n * ε)
  refine ⟨fun w => σ.mix.wordTest (σ.state w) (n * μ) (n * ε),
    fun w => (h w).1, fun w => (h w).2, ?_, ?_⟩
  · intro w
    refine (σ.mix.wordTest_false (σ.state w) (n * μ) (n * ε)).trans_eq ?_
    dsimp only [σ, μ, holevoChi]
    rw [mix_iid, Density.vonNeumannEntropy_tensorCopies]
    congr 1
    ring
  · refine (sum_miss σ (n * μ) (mul_pos hn' hε)).trans_eq ?_
    dsimp only [σ, μ]
    rw [e.sum_iid_entropyVariance n, e.mix_iid, Density.entropyVariance_tensorCopies]
    field_simp

end Ensemble

end Qudit
