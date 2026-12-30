/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/InformationTheory/IIDConcentration.lean: iid_average_deviation_le becomes
sum_iid_le_of_deviation, using the existing centered second moment.
ToMathlib/InformationTheory/TypicalSequence.lean: typicalSeq, sum_typicalSeq_ge and
card_typicalSeq_{le,ge_of_le_sum} become typicalSet and its mass and size bounds.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.Independent
public import FQFP.Analysis.SpecialFunctions.Entropy
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Equipartition for a finite memoryless source

Nielsen and Chuang, Theorem 12.2. The tolerance is in nats per symbol.
The exponential lower bound excludes words of probability zero.
-/

@[expose] public noncomputable section

open Finset Real Filter Topology

namespace Convexity.StdSimplex

variable {α : Type*} [Fintype α] (p : StdSimplex ℝ α) {n : ℕ} {ε : ℝ}

/-- Chebyshev bound on any event where the empirical sum deviates by at least
`n * ε` on the support. Values of the observable off the support are immaterial. -/
theorem sum_iid_le_of_deviation (f : α → ℝ) {m : ℝ} (hm : ∑ a, p.weights a * f a = m)
    (hn : 0 < n) (hε : 0 < ε) (s : Finset (Fin n → α))
    (hs : ∀ w ∈ s, (p.iid n).weights w ≠ 0 → n * ε ≤ |(∑ i, f (w i)) - n * m|) :
    ∑ w ∈ s, (p.iid n).weights w ≤ (∑ a, p.weights a * (f a - m) ^ 2) / (n * ε ^ 2) := by
  have hc : ∑ a, p.weights a * (f a - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hm, ← sum_mul, total_of_fintype, one_mul, sub_self]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  rw [← p.sum_iid_sq n _ hc, mul_left_comm, ← mul_assoc (n : ℝ), ← sq, ← mul_pow, sum_mul]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun w _ _ => mul_nonneg ((p.iid n).weights_nonneg w) (sq_nonneg _)))
  intro w hw
  by_cases h : (p.iid n).weights w = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ ((p.iid n).weights_nonneg w)
  simpa only [sq_abs, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    using pow_le_pow_left₀ (by positivity) (hs w hw h) 2

/-- Typical words of length `n` at tolerance `ε`. -/
def typicalSet (n : ℕ) (ε : ℝ) : Finset (Fin n → α) :=
  univ.filter fun w => exp (-n * (p.shannonEntropy + ε)) ≤ (p.iid n).weights w ∧
    (p.iid n).weights w ≤ exp (-n * (p.shannonEntropy - ε))

/-- The probability window defining typicality. -/
theorem mem_typicalSet {w : Fin n → α} :
    w ∈ p.typicalSet n ε ↔ exp (-n * (p.shannonEntropy + ε)) ≤ (p.iid n).weights w ∧
      (p.iid n).weights w ≤ exp (-n * (p.shannonEntropy - ε)) := by
  simp only [typicalSet, mem_filter, mem_univ, true_and]

/-- At most exponentially many words are typical. -/
theorem card_typicalSet_le (n : ℕ) (ε : ℝ) :
    ((p.typicalSet n ε).card : ℝ) ≤ exp (n * (p.shannonEntropy + ε)) := by
  rw [← mul_le_mul_iff_left₀ (exp_pos (-n * (p.shannonEntropy + ε))), ← exp_add,
    neg_mul, add_neg_cancel, exp_zero, ← nsmul_eq_mul, ← sum_const, ← neg_mul]
  exact (sum_le_sum fun w hw => (p.mem_typicalSet.mp hw).1).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => (p.iid n).weights_nonneg w)).trans_eq (p.iid n).total_of_fintype)

/-- The typical mass gives the matching lower bound on cardinality. -/
theorem sum_typicalSet_le_card_mul (n : ℕ) (ε : ℝ) :
    ∑ w ∈ p.typicalSet n ε, (p.iid n).weights w ≤
      (p.typicalSet n ε).card * exp (-n * (p.shannonEntropy - ε)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun w hw => (p.mem_typicalSet.mp hw).2

/-- Finite-block bound on the probability of missing the typical set. -/
theorem one_sub_sum_typicalSet_le (hn : 0 < n) (hε : 0 < ε) :
    1 - ∑ w ∈ p.typicalSet n ε, (p.iid n).weights w ≤
      (∑ a, p.weights a * (-log (p.weights a) - p.shannonEntropy) ^ 2) / (n * ε ^ 2) := by
  classical
  rw [← (p.iid n).total_of_fintype, ← sum_sdiff (subset_univ (p.typicalSet n ε)),
    add_sub_cancel_right]
  apply p.sum_iid_le_of_deviation _ p.shannonEntropy_eq_sum_mul_neg_log.symm hn hε
  intro w hw h
  have hp := lt_of_le_of_ne ((p.iid n).weights_nonneg w) (Ne.symm h)
  have he : ∑ i, -log (p.weights (w i)) = -log ((p.iid n).weights w) := by
    rw [weights_iid] at h
    rw [sum_neg_distrib, weights_iid, log_prod (prod_ne_zero_iff.mp h)]
  rw [he]
  by_contra! hlt
  rw [abs_lt] at hlt
  apply (mem_sdiff.mp hw).2
  rw [mem_typicalSet, ← le_log_iff_exp_le hp, ← log_le_iff_le_exp hp]
  constructor <;> linarith

/-- Asymptotic equipartition for a finite alphabet, including sources with zeros. -/
theorem tendsto_sum_typicalSet (hε : 0 < ε) :
    Tendsto (fun n => ∑ w ∈ p.typicalSet n ε, (p.iid n).weights w) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (pow_pos hε 2)
  have ht := h.const_div_atTop (∑ a, p.weights a * (-log (p.weights a) - p.shannonEntropy) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ht.const_sub 1) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_le_comm.mp (p.one_sub_sum_typicalSet_le hn hε)
  · exact Eventually.of_forall fun n => (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => (p.iid n).weights_nonneg w)).trans_eq (p.iid n).total_of_fintype

end Convexity.StdSimplex
