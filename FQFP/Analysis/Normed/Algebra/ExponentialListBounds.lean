/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import FQFP.RingTheory.PowerSeries.Noncommutative.ExponentialListCoefficients
public import FQFP.Analysis.Normed.Algebra.ExponentialList
public import FQFP.Analysis.Normed.Algebra.Logarithm
public import FQFP.Analysis.Normed.Algebra.PowerTruncation

/-!
# Coefficient and truncation bounds for ordered exponential products

The sum of the argument norms bounds the Cauchy coefficients and tails of any finite
ordered product of exponentials. Only estimates that include degree zero require
`NormOneClass`. Below total norm `log 2` these estimates also bound
the error from truncating the homogeneous powers in a finite logarithm polynomial.
-/

@[expose] public noncomputable section

open Finset Finset.Nat NormedSpace

namespace FQFP

/-- The scalar factorial convolution is the coefficient of the exponential at a sum. -/
lemma factorial_convolution (x y : ℝ) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, (x ^ ij.1 / Nat.factorial ij.1) *
      (y ^ ij.2 / Nat.factorial ij.2)) = (x + y) ^ n / Nat.factorial n := by
  rw [(Commute.all x y).add_pow' n, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := mem_antidiagonal.mp hij
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← h, Nat.cast_add_choose]
  field_simp

/-- Uniform power-truncation errors control the corresponding finite logarithm. -/
lemma norm_logPartialSum_sub_sum_positivePowerTrunc_le_of_pow
    {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    (y : B) (u : ℕ → B) (n : ℕ) {M : ℝ}
    (h : ∀ k < n, ‖y ^ k - positivePowerTrunc u k n‖ ≤ M) :
    ‖logPartialSum B n y - ∑ k ∈ range n, logCoeff k • positivePowerTrunc u k n‖ ≤
      (∑ k ∈ range n, ‖logCoeff k‖) * M := by
  rw [logPartialSum, ← sum_sub_distrib]
  simp only [← smul_sub]
  rw [sum_mul]
  exact norm_sum_le_of_le _ fun k hk ↦ (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (norm_nonneg _))

/-- The absolute coefficient sum of a finite logarithm is at most its cutoff. -/
lemma sum_norm_logCoeff_le (n : ℕ) : (∑ k ∈ range n, ‖logCoeff k‖) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ ↦ norm_logCoeff_le_one k
    _ = _ := by simp

/-- A finite sum of norms is nonnegative. -/
lemma list_sum_norm_nonneg {B : Type*} [SeminormedAddGroup B] (l : List B) :
    0 ≤ (l.map norm).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact norm_nonneg a

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]

/-- At positive degree, a zero-degree factor in the convolution acts as the identity.
Cancelling it before taking norms avoids any assumption on the norm of the unit. -/
lemma norm_expListTerm_le_of_pos (l : List A) {n : ℕ} (hn : 0 < n) :
    ‖expListTerm l n‖ ≤ (l.map norm).sum ^ n / Nat.factorial n := by
  induction l generalizing n with
  | nil => simp [expListTerm, hn.ne']
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← factorial_convolution, expListTerm]
    refine norm_sum_le_of_le _ ?_
    rintro ⟨i, j⟩ hij
    have hij' : i + j = n := mem_antidiagonal.mp hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using ih (n := j) (by lia)
    have ha : ‖(i.factorial : ℚ)⁻¹ • a ^ i‖ ≤ ‖a‖ ^ i / i.factorial := by
      rw [norm_exp_term]
      exact div_le_div_of_nonneg_right (norm_pow_le' a hi) (by positivity)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using ha
    exact norm_mul_le_of_le ha (ih hj)

/-- The power bound for positive degrees does not require a normalized unit. -/
lemma norm_expListTerm_le_pow_of_pos (l : List A) {n : ℕ} (hn : 0 < n) :
    ‖expListTerm l n‖ ≤ (l.map norm).sum ^ n := by
  have hf : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  exact (norm_expListTerm_le_of_pos l hn).trans
    (div_le_self (pow_nonneg (list_sum_norm_nonneg l) n) hf)

section

variable [NormOneClass A]

/-- Every list coefficient is bounded by the corresponding scalar exponential coefficient. -/
lemma norm_expListTerm_le (l : List A) (n : ℕ) :
    ‖expListTerm l n‖ ≤ (l.map norm).sum ^ n / Nat.factorial n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact norm_expListTerm_le_of_pos l hn

/-- Dropping the factorial gives a homogeneous power bound. -/
lemma norm_expListTerm_le_pow (l : List A) (n : ℕ) :
    ‖expListTerm l n‖ ≤ (l.map norm).sum ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact norm_expListTerm_le_pow_of_pos l hn

end

/-- The positive-degree factorial bound gives absolute summability without completeness. -/
lemma summable_norm_expListTerm (l : List A) : Summable fun i => ‖expListTerm l i‖ := by
  apply Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial (l.map norm).sum)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  simpa only [norm_norm] using norm_expListTerm_le_of_pos l hn

section

variable [CompleteSpace A]

/-- The factorial convolution coefficients sum to the ordered exponential product. -/
lemma hasSum_expListTerm (l : List A) :
    HasSum (expListTerm l) (l.map exp).prod := by
  induction l with
  | nil =>
    simpa only [expListTerm, List.map_nil, List.prod_nil] using
      (hasSum_ite_eq (0 : ℕ) (1 : A))
  | cons a l ih =>
    rw [(summable_norm_expListTerm (a :: l)).of_norm.hasSum_iff, List.map_cons, List.prod_cons,
      ← ih.tsum_eq, congrFun exp_eq_tsum_rat a]
    simp only [expListTerm]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (norm_expSeries_summable' (𝕂 := ℚ) a) (summable_norm_expListTerm l)).symm

/-- Subtracting the constant coefficient removes the need to normalize the unit. -/
lemma norm_prod_exp_sub_sum_le_of_pos (l : List A) {n : ℕ} (hn : 0 < n) :
    ‖(l.map exp).prod - ∑ i ∈ range n, expListTerm l i‖ ≤
      Real.exp (l.map norm).sum - ∑ i ∈ range n, (l.map norm).sum ^ i / Nat.factorial i :=
  norm_sub_sum_le_real_exp_tail_of_le (hasSum_expListTerm l) n fun _ hi =>
    norm_expListTerm_le_of_pos l (hn.trans_le hi)

end

section

variable [NormOneClass A] [CompleteSpace A]

/-- Every product tail is bounded by the corresponding real exponential tail. -/
lemma norm_prod_exp_sub_sum_le (l : List A) (n : ℕ) :
    ‖(l.map exp).prod - ∑ i ∈ range n, expListTerm l i‖ ≤
      Real.exp ((l.map norm).sum) -
        ∑ i ∈ range n, (l.map norm).sum ^ i / Nat.factorial i :=
  norm_sub_sum_le_real_exp_tail _ _ _ (hasSum_expListTerm l) (norm_expListTerm_le l) n

/-- A bound on the total argument norm controls any ordered exponential product tail. -/
lemma norm_prod_exp_sub_sum_le_mul_exp (l : List A) (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hl : (l.map norm).sum ≤ s) :
    ‖(l.map exp).prod - ∑ i ∈ range n, expListTerm l i‖ ≤
      (s ^ n / Nat.factorial n) * Real.exp s := by
  have hl0 := list_sum_norm_nonneg l
  refine (norm_prod_exp_sub_sum_le l n).trans ((real_exp_sub_sum_le_mul_exp hl0 n).trans ?_)
  gcongr

end

variable [CompleteSpace A]

/-- For `n ≥ 2` and `s < log 2`, the factorial in the tail bound absorbs `exp s`. -/
lemma norm_prod_exp_sub_sum_le_pow (l : List A) (n : ℕ) (hn : 2 ≤ n)
    (hl : (l.map norm).sum < Real.log 2) :
    ‖(l.map exp).prod - ∑ i ∈ range n, expListTerm l i‖ ≤ (l.map norm).sum ^ n := by
  have hs := list_sum_norm_nonneg l
  have he := (Real.lt_log_iff_exp_lt zero_lt_two).mp hl
  have hf : (2 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 2 ≤ n.factorial from Nat.factorial_le hn)
  refine (norm_prod_exp_sub_sum_le_of_pos l (n := n) (by lia)).trans
    ((real_exp_sub_sum_le_mul_exp hs n).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (he.le.trans hf) (pow_nonneg hs n)

/-- The positive product part has norm at most twice the total argument norm. -/
lemma norm_prod_exp_sub_one_le_two_mul (l : List A)
    (hl : (l.map norm).sum < Real.log 2) :
    ‖(l.map exp).prod - 1‖ ≤ 2 * (l.map norm).sum :=
  (norm_prod_exp_sub_one_le l).trans
    (real_exp_sub_one_le_two_mul (list_sum_norm_nonneg l)
      (hl.le.trans ((Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num))))

/-- Every power of the positive product has the common homogeneous tail bound. -/
lemma norm_prod_exp_sub_one_pow_sub_positivePowerTrunc_le (l : List A)
    (hl : (l.map norm).sum < Real.log 2) (k n : ℕ) (hkn : k < n) :
    ‖((l.map exp).prod - 1) ^ k - positivePowerTrunc (expListTerm l) k n‖ ≤
      (2 : ℝ) ^ (n - 1) * (l.map norm).sum ^ n := by
  apply norm_pow_sub_positivePowerTrunc_le _ _ (list_sum_norm_nonneg l)
    (norm_prod_exp_sub_one_le_two_mul l hl) k n hkn
    (fun _ hi _ => norm_expListTerm_le_pow_of_pos l hi)
  intro j hj _
  have hsum : (∑ i ∈ range j, expListTerm l i) =
      1 + ∑ i ∈ range (j - 1), expListTerm l (i + 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by lia]
    rw [sum_range_succ', expListTerm_zero, add_comm]
  have h := norm_prod_exp_sub_sum_le_pow l j hj hl
  simpa only [hsum, sub_add_eq_sub_sub] using h

/-- The finite logarithm error retains the norms of the logarithm coefficients. -/
lemma norm_logPartialSum_prod_exp_sub_sum_le_weighted (l : List A)
    (hl : (l.map norm).sum < Real.log 2) (n : ℕ) :
    ‖logPartialSum A n ((l.map exp).prod - 1) -
      ∑ k ∈ range n, logCoeff k • positivePowerTrunc (expListTerm l) k n‖ ≤
      (∑ k ∈ range n, ‖logCoeff k‖) * 2 ^ (n - 1) * (l.map norm).sum ^ n := by
  simpa only [mul_assoc] using
    norm_logPartialSum_sub_sum_positivePowerTrunc_le_of_pow ((l.map exp).prod - 1) (expListTerm l) n
      (fun k hk ↦ norm_prod_exp_sub_one_pow_sub_positivePowerTrunc_le l hl k n hk)

/-- Bounding each logarithm coefficient by one gives a bound in terms of the cutoff. -/
lemma norm_logPartialSum_prod_exp_sub_sum_le (l : List A)
    (hl : (l.map norm).sum < Real.log 2) (n : ℕ) :
    ‖logPartialSum A n ((l.map exp).prod - 1) -
      ∑ k ∈ range n, logCoeff k • positivePowerTrunc (expListTerm l) k n‖ ≤
      (n : ℝ) * 2 ^ (n - 1) * (l.map norm).sum ^ n :=
  (norm_logPartialSum_prod_exp_sub_sum_le_weighted l hl n).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sum_norm_logCoeff_le n) (by positivity))
      (pow_nonneg (list_sum_norm_nonneg l) n))

end FQFP
