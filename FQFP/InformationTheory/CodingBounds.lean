/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ProductStateCodeExpurgation.lean: counting in exists_expurgated.
AxQM/Core/ProductStateAvgAchievable.lean: exponential slack in
isProductStateAchievableRate_of_lt, here with twice the target message count.
AxQM/NC/Ch12/Theorem12_8.lean: limit in IsProductStateAchievableRate.le_channelHolevoChi.
These estimates apply to classical and product-state codes alike.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Counting and limit estimates for coding theorems -/

public section

open Filter Topology Real Finset

namespace InformationTheory

/-- At least half the messages have error at most twice an upper bound on the mean. -/
theorem card_le_twice_card_filter {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a) (hs : ∑ i, f i ≤ Fintype.card ι * a) :
    Fintype.card ι ≤ 2 * (univ.filter fun i => f i ≤ 2 * a).card := by
  classical
  let s := univ.filter fun i => f i ≤ 2 * a
  change Fintype.card ι ≤ 2 * s.card
  have hc := card_add_card_compl s
  by_cases h : sᶜ = ∅
  · rw [h, card_empty] at hc
    lia
  have hl : ∑ _i ∈ sᶜ, 2 * a < Fintype.card ι * a := by
    refine lt_of_lt_of_le ?_ hs
    apply lt_of_lt_of_le (sum_lt_sum_of_nonempty (ne_empty_iff_nonempty.mp h)
      (fun i hi => show 2 * a < f i by simpa [s] using hi))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hl
  have ht : (sᶜ : Finset ι).card * 2 < Fintype.card ι := by
    exact_mod_cast lt_of_mul_lt_mul_right hl ha
  lia

/-- Doubling a rounded exponential message count costs at most a factor of four. -/
theorem exp_message_bound {R : ℝ} (hR : 0 ≤ R) (S : ℝ) (n : ℕ) :
    (↑(2 * ⌈exp (n * R)⌉₊ : ℕ) : ℝ) * exp (-(n : ℝ) * S) ≤ 4 * exp (R - S) ^ n := by
  have ht := one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hR)
  rw [← exp_natCast_mul, mul_sub, sub_eq_add_neg, ← neg_mul, exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  push_cast
  linarith [(Nat.ceil_lt_add_one (exp_pos (n * R)).le).le]

/-- Divide a finite-block Fano bound by block length and pass to the limit.
Both the rate and the single-use upper bound are in nats. -/
theorem rate_le_of_fano {R C : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ n : ℕ, (1 - e n) * log (⌈exp (n * R)⌉₊ : ℝ) ≤ log 2 + n * C) : R ≤ C := by
  have hl : Tendsto (fun n => (1 - e n) * R) atTop (𝓝 R) := by
    simpa using (he.const_sub 1).mul_const R
  have hr : Tendsto (fun n : ℕ => log 2 / n + C) atTop (𝓝 C) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (log 2)).add_const C
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_gt_atTop 0, he.eventually (gt_mem_nhds zero_lt_one)] with n hn h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := log_le_log (exp_pos (n * R)) (Nat.le_ceil _)
  rw [log_exp] at hlog
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [mul_add, mul_div_cancel₀ _ hn'.ne', mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr h.le)).trans (hf n)

end InformationTheory
