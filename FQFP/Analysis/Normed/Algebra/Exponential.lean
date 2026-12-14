/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential bounds in a normed algebra

Bounds for `NormedSpace.exp`, its finite Taylor remainders, and products of exponentials.
These estimates form a common analytic foundation for BCH and product-formula errors.

## Main results

* `norm_exp_le`: the exponential norm is bounded by the real exponential of the norm.
* `norm_sub_sum_le_real_exp_tail`: a factorial coefficient bound controls a series tail.
* `norm_exp_sub_sum_le`: the Taylor remainder is bounded by the scalar exponential tail.
* `norm_exp_sub_sum_le_of_pos`: positive-order remainders do not require `‖1‖ = 1`.
* `real_exp_sub_sum_le_geometric`: a factorial-geometric bound for every scalar tail.
* `real_exp_sub_sum_le_pow_of_le_one_sub_inv_factorial`: a power bound at an order-dependent radius.
* `norm_exp_mul_exp_sub_one_le`: a product estimate independent of convergence thresholds.
* `TrotterError.exp_neg_mul_self`, `TrotterError.exp_mul_neg_self`: inverse cancellation.
* `exp_log_two_denominator_bounds`: positivity and upper bound for the BCH denominator.
-/

@[expose] public section

open Finset NormedSpace

namespace TrotterError

/-- `exp (-x) * exp x = 1`. -/
lemma exp_neg_mul_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    exp (-x) * exp x = 1 := by
  simpa using (exp_add_of_commute (Commute.refl x).neg_left).symm

/-- `exp x * exp (-x) = 1`. -/
lemma exp_mul_neg_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    exp x * exp (-x) = 1 := by
  simpa using (exp_add_of_commute (Commute.refl x).neg_right).symm

/-- `exp (t • x) = exp ((t / (r : ℝ)) • x) ^ r` for `r > 0`. -/
lemma exp_smul_eq_pow_of_div {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [NormedSpace ℝ 𝔸] (x : 𝔸) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    exp (t • x) = exp ((t / (r : ℝ)) • x) ^ r := by
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul (R := ℝ), smul_smul,
    mul_div_cancel₀ _ (by positivity)]

end TrotterError

namespace FQFP

/-- The BCH convergence denominator lies in `(0, 1]` on the nonnegative convergence range. -/
lemma exp_log_two_denominator_bounds {s : ℝ} (hs : 0 ≤ s) (h : s < Real.log 2) :
    0 < 2 - Real.exp s ∧ 2 - Real.exp s ≤ 1 :=
  ⟨sub_pos.mpr ((Real.lt_log_iff_exp_lt (by norm_num)).mp h),
    by linarith only [Real.one_le_exp hs]⟩

noncomputable section

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- The factorial denominator scales the norm of the power exactly, including degree zero. -/
lemma norm_exp_term (a : 𝔸) (n : ℕ) :
    ‖(Nat.factorial n : ℚ)⁻¹ • a ^ n‖ = ‖a ^ n‖ / Nat.factorial n := by
  rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast,
    inv_mul_eq_div]

/-- Each term of the exponential series is bounded by `‖a‖^n / n!`. -/
lemma norm_exp_term_le [NormOneClass 𝔸] (a : 𝔸) (n : ℕ) :
    ‖(Nat.factorial n : ℚ)⁻¹ • a ^ n‖ ≤ ‖a‖ ^ n / Nat.factorial n := by
  rw [norm_exp_term]
  exact div_le_div_of_nonneg_right (norm_pow_le a n) (by positivity)

/-- The exponential norm is bounded by the real exponential of the norm. -/
lemma norm_exp_le [NormOneClass 𝔸] (a : 𝔸) : ‖exp a‖ ≤ Real.exp ‖a‖ := by
  rw [NormedSpace.exp_eq_tsum ℚ, Real.exp_eq_exp_ℝ]
  exact tsum_of_norm_bounded (expSeries_div_hasSum_exp ‖a‖) (norm_exp_term_le a)

variable [CompleteSpace 𝔸]

/-! ### The real exponential series and its tails -/

/-- The real exponential series sums to `Real.exp`. -/
lemma hasSum_real_exp (r : ℝ) :
    HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * r ^ n) (Real.exp r) := by
  simpa only [smul_eq_mul, Real.exp_eq_exp_ℝ] using
    (exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) r)

/-- The tail of the real exponential series after the first `k` terms sums to `Real.exp r`
minus the corresponding partial sum. -/
lemma hasSum_real_exp_tail (r : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (Nat.factorial (n + k) : ℝ)⁻¹ * r ^ (n + k))
      (Real.exp r - ∑ i ∈ range k, (Nat.factorial i : ℝ)⁻¹ * r ^ i) :=
  (hasSum_nat_add_iff' k).mpr (hasSum_real_exp r)

/-! ### Bounds for the exponential series -/

/-- A Taylor remainder only needs a majorant for the terms omitted by the partial sum. -/
lemma norm_sub_sum_le_real_exp_tail_of_le {B : Type*} [SeminormedAddCommGroup B]
    {u : ℕ → B} {p : B} {s : ℝ} (ht : HasSum u p) (n : ℕ)
    (hu : ∀ i ≥ n, ‖u i‖ ≤ s ^ i / Nat.factorial i) :
    ‖p - ∑ i ∈ range n, u i‖ ≤ Real.exp s - ∑ i ∈ range n, s ^ i / Nat.factorial i := by
  rw [Real.exp_eq_exp_ℝ]
  exact ((hasSum_nat_add_iff' n).mpr ht).norm_le_of_bounded
    ((hasSum_nat_add_iff' n).mpr (expSeries_div_hasSum_exp s)) fun k => hu (k + n) (by lia)

/-- A factorial coefficient majorant controls every tail of a convergent homogeneous series. -/
lemma norm_sub_sum_le_real_exp_tail {B : Type*} [NormedAddCommGroup B]
    (u : ℕ → B) (p : B) (s : ℝ) (ht : HasSum u p)
    (hu : ∀ n, ‖u n‖ ≤ s ^ n / Nat.factorial n) (n : ℕ) :
    ‖p - ∑ i ∈ range n, u i‖ ≤ Real.exp s - ∑ i ∈ range n, s ^ i / Nat.factorial i :=
  norm_sub_sum_le_real_exp_tail_of_le ht n fun i _ => hu i

/-- The parametrized exponential remainder bound: the tail of the exponential series after
the first `n` terms is bounded by the corresponding tail of the real exponential series. -/
theorem norm_exp_sub_sum_le [NormOneClass 𝔸] (x : 𝔸) (n : ℕ) :
    ‖exp x - ∑ i ∈ range n, (Nat.factorial i : ℚ)⁻¹ • x ^ i‖
      ≤ Real.exp ‖x‖ - ∑ i ∈ range n, ‖x‖ ^ i / Nat.factorial i :=
  norm_sub_sum_le_real_exp_tail _ _ _
    (exp_series_hasSum_exp' (𝕂 := ℚ) x) (norm_exp_term_le x) n

/-- Once the constant term is subtracted, no normalization of the unit is needed. -/
theorem norm_exp_sub_sum_le_of_pos (x : 𝔸) {n : ℕ} (hn : 0 < n) :
    ‖exp x - ∑ i ∈ range n, (Nat.factorial i : ℚ)⁻¹ • x ^ i‖ ≤
      Real.exp ‖x‖ - ∑ i ∈ range n, ‖x‖ ^ i / Nat.factorial i := by
  refine norm_sub_sum_le_real_exp_tail_of_le (exp_series_hasSum_exp' (𝕂 := ℚ) x) n fun i hi => ?_
  rw [norm_exp_term]
  exact div_le_div_of_nonneg_right (norm_pow_le' x (hn.trans_le hi)) (by positivity)

/-- `‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1` in any complete normed algebra. -/
theorem norm_exp_sub_one_le (x : 𝔸) : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  simpa using norm_exp_sub_sum_le_of_pos x (n := 1) (by decide)

/-- Exponential bounds on the distances from one compose under multiplication. -/
lemma norm_mul_sub_one_le_exp_add {A : Type*} [NormedRing A] {x y : A} {s t : ℝ}
    (hx : ‖x - 1‖ ≤ Real.exp s - 1) (hy : ‖y - 1‖ ≤ Real.exp t - 1) :
    ‖x * y - 1‖ ≤ Real.exp (s + t) - 1 := by
  rw [show x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) by noncomm_ring]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hx hy) hx) hy).trans_eq ?_
  rw [Real.exp_add]
  ring

/-- The distance from a product of exponentials to `1` is bounded by the scalar exponential
at the sum of the norms, minus `1`. -/
theorem norm_exp_mul_exp_sub_one_le (a b : 𝔸) :
    ‖exp a * exp b - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) - 1 :=
  norm_mul_sub_one_le_exp_add (norm_exp_sub_one_le a) (norm_exp_sub_one_le b)

/-- Below `log 2` the scalar exponential increment lies below one. -/
lemma real_exp_sub_one_lt_one {s : ℝ} (hs : s < Real.log 2) : Real.exp s - 1 < 1 := by
  linarith only [(Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mp hs]

/-- The BCH smallness condition puts the product inside the logarithm's unit ball. -/
theorem norm_exp_mul_exp_sub_one_lt_one (a b : 𝔸) (hab : ‖a‖ + ‖b‖ < Real.log 2) :
    ‖exp a * exp b - 1‖ < 1 :=
  (norm_exp_mul_exp_sub_one_le a b).trans_lt (real_exp_sub_one_lt_one hab)

/-- A single exponential lies in the logarithm's unit ball when `‖a‖ < log 2`. -/
theorem norm_exp_sub_one_lt_one (a : 𝔸) (ha : ‖a‖ < Real.log 2) :
    ‖exp a - 1‖ < 1 :=
  (norm_exp_sub_one_le a).trans_lt (real_exp_sub_one_lt_one ha)

/-! ### Taylor remainders of the real exponential

A factorial-geometric majorant controls every real exponential tail on `[0, 1)`.
Its low-order specializations give polynomial bounds on smaller intervals.

These are statements about `Real.exp` alone, so they carry no algebra variables. -/

/-- The first omitted term times the exponential bounds the entire tail on `[0, ∞)`. -/
lemma real_exp_sub_sum_le_mul_exp {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    Real.exp s - ∑ i ∈ range n, s ^ i / Nat.factorial i ≤
      (s ^ n / Nat.factorial n) * Real.exp s := by
  simp only [div_eq_inv_mul]
  refine hasSum_le (fun k => ?_) (hasSum_real_exp_tail s n)
    ((hasSum_real_exp s).mul_left ((n.factorial : ℝ)⁻¹ * s ^ n))
  have hf : (Nat.factorial k : ℝ) * Nat.factorial n ≤ Nat.factorial (k + n) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add k n)
  calc
    _ ≤ ((Nat.factorial k : ℝ) * Nat.factorial n)⁻¹ * s ^ (k + n) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hf) (pow_nonneg hs _)
    _ = _ := by
      rw [pow_add, mul_inv_rev]
      ac_rfl

/-- A factorial-geometric majorant for the real exponential tail. -/
theorem real_exp_sub_sum_le_geometric {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (n : ℕ) :
    Real.exp s - ∑ i ∈ range n, (Nat.factorial i : ℝ)⁻¹ * s ^ i ≤
      s ^ n / ((Nat.factorial n : ℝ) * (1 - s)) := by
  simp_rw [inv_mul_eq_div]
  refine (real_exp_sub_sum_le_mul_exp hs n).trans ?_
  rw [div_mul_eq_div_mul_one_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval hs hs1) (by positivity)

/-- When `s ≤ 1 - 1 / n!`, the exponential tail is bounded by the first omitted power `s ^ n`. -/
lemma real_exp_sub_sum_le_pow_of_le_one_sub_inv_factorial {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) (hsn : s ≤ 1 - (n.factorial : ℝ)⁻¹) :
    Real.exp s - ∑ i ∈ range n, s ^ i / Nat.factorial i ≤ s ^ n := by
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have h : (n.factorial : ℝ)⁻¹ ≤ 1 - s := by linarith only [hsn]
  have hs1 : s < 1 := sub_pos.mp ((inv_pos.mpr hf).trans_le h)
  have hd : 1 ≤ (n.factorial : ℝ) * (1 - s) := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hf).mp h
  refine le_trans ?_ (div_le_self (pow_nonneg hs n) hd)
  simpa only [div_eq_inv_mul] using real_exp_sub_sum_le_geometric hs hs1 n

/-- Every exponential tail of order at least two is bounded by its first omitted power
on the nonnegative half-radius ball. -/
lemma real_exp_sub_sum_le_pow {s : ℝ} (hs : 0 ≤ s) (hs_half : s < 1 / 2)
    (n : ℕ) (hn : 2 ≤ n) :
    Real.exp s - ∑ i ∈ range n, s ^ i / Nat.factorial i ≤ s ^ n := by
  have hf : (2 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 2 ≤ n.factorial from Nat.factorial_le hn)
  have hinv := inv_anti₀ zero_lt_two hf
  exact real_exp_sub_sum_le_pow_of_le_one_sub_inv_factorial hs n (by linarith only [hs_half, hinv])

/-- **Third-order Taylor remainder of `Real.exp`, `1/(1 - r)` form**:
`exp r - 1 - r - r²/2 ≤ r³ / (6 (1 - r))` for `0 ≤ r < 1`. -/
theorem real_exp_third_order_le_div {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Real.exp r - 1 - r - r ^ 2 / 2 ≤ r ^ 3 / (6 * (1 - r)) := by
  simpa [sum_range_succ, Nat.factorial, inv_mul_eq_div, sub_add_eq_sub_sub] using
    real_exp_sub_sum_le_geometric hr hr1 3

/-- **Third-order Taylor remainder of `Real.exp`, cubic form**:
`exp r - 1 - r - r²/2 ≤ r³` for `0 ≤ r < 5/6`. -/
theorem real_exp_third_order_le_cube {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 5 / 6) :
    Real.exp r - 1 - r - r ^ 2 / 2 ≤ r ^ 3 := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    real_exp_sub_sum_le_pow_of_le_one_sub_inv_factorial hr 3
      (hr1.le.trans (by norm_num [Nat.factorial]))

/-- The real exponential tail is bounded by the first omitted power on `[0, 3/4)`. -/
lemma real_exp_fourth_order_le_quartic {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 3 / 4) :
    Real.exp s - 1 - s - s ^ 2 / 2 - s ^ 3 / 6 ≤ s ^ 4 := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    real_exp_sub_sum_le_pow_of_le_one_sub_inv_factorial hs 4
      (hs1.le.trans (by norm_num [Nat.factorial]))

/-- The real exponential tail is bounded by the first omitted power on `[0, 3/4)`. -/
lemma real_exp_fifth_order_le_quintic {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 3 / 4) :
    Real.exp s - 1 - s - s ^ 2 / 2 - s ^ 3 / 6 - s ^ 4 / 24 ≤ s ^ 5 := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    real_exp_sub_sum_le_pow_of_le_one_sub_inv_factorial hs 5
      (hs1.le.trans (by norm_num [Nat.factorial]))

/-- The quadratic real exponential error on `[0, 1]`. -/
lemma real_exp_sub_one_sub_id_le_sq {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 - s ≤ s ^ 2 :=
  (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hs]))

/-- A radius bound controls every power of the scalar exponential increment. -/
lemma real_exp_sub_one_pow_le_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (n : ℕ) : (Real.exp s - 1) ^ n ≤ (1 + t) ^ n * s ^ n := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp hs)) ?_ n
  rw [add_mul, one_mul]
  linarith only [real_exp_sub_one_sub_id_le_sq hs (hst.trans ht),
    mul_le_mul_of_nonneg_right hst hs]

/-- On the unit interval the exponential increment is at most twice the input. -/
lemma real_exp_sub_one_le_two_mul {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 ≤ 2 * s := by
  simpa only [pow_one, one_add_one_eq_two] using real_exp_sub_one_pow_le_of_le hs hs1 le_rfl 1

/-! ### Taylor remainders in a normed algebra

The positive-order bounds follow from `norm_exp_sub_sum_le_of_pos`, even when the norm of
the unit differs from one. -/

/-- **Second-order Taylor remainder of `exp`**:
`‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖`. -/
theorem norm_exp_sub_one_sub_id_le (x : 𝔸) :
    ‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    norm_exp_sub_sum_le_of_pos x (n := 2) (by decide)

/-- The error after the linear part of a product of two exponentials is bounded by the
quadratic scalar exponential remainder at the sum of the norms. -/
theorem norm_exp_mul_exp_sub_one_sub_add_le (a b : 𝔸) :
    ‖exp a * exp b - 1 - (a + b)‖ ≤
      Real.exp (‖a‖ + ‖b‖) - 1 - (‖a‖ + ‖b‖) := by
  rw [show exp a * exp b - 1 - (a + b) =
    (exp a - 1) * (exp b - 1) + (exp a - 1 - a) + (exp b - 1 - b) by
      noncomm_ring]
  have h := norm_add_le_of_le
    (norm_add_le_of_le (norm_mul_le_of_le (norm_exp_sub_one_le a) (norm_exp_sub_one_le b))
      (norm_exp_sub_one_sub_id_le a)) (norm_exp_sub_one_sub_id_le b)
  refine h.trans_eq ?_
  rw [Real.exp_add]
  ring

/-- **Third-order Taylor remainder of `exp`**:
`‖exp x - 1 - x - x²/2‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ - ‖x‖²/2`. -/
theorem norm_exp_sub_one_sub_id_sub_sq_le (x : 𝔸) :
    ‖exp x - 1 - x - (2 : ℚ)⁻¹ • x ^ 2‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ - ‖x‖ ^ 2 / 2 := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    norm_exp_sub_sum_le_of_pos x (n := 3) (by decide)

/-- The exponential remainder after the cubic term is bounded by the real tail. -/
lemma norm_exp_sub_cubic_le (x : 𝔸) :
    ‖exp x - 1 - x - (2 : ℚ)⁻¹ • x ^ 2 - (6 : ℚ)⁻¹ • x ^ 3‖ ≤
      Real.exp ‖x‖ - 1 - ‖x‖ - ‖x‖ ^ 2 / 2 - ‖x‖ ^ 3 / 6 := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    norm_exp_sub_sum_le_of_pos x (n := 4) (by decide)

/-- The exponential remainder after the quartic term is bounded by the real tail. -/
lemma norm_exp_sub_quartic_le (x : 𝔸) :
    ‖exp x - 1 - x - (2 : ℚ)⁻¹ • x ^ 2 - (6 : ℚ)⁻¹ • x ^ 3 - (24 : ℚ)⁻¹ • x ^ 4‖ ≤
      Real.exp ‖x‖ - 1 - ‖x‖ - ‖x‖ ^ 2 / 2 - ‖x‖ ^ 3 / 6 - ‖x‖ ^ 4 / 24 := by
  simpa [sum_range_succ, Nat.factorial, sub_add_eq_sub_sub] using
    norm_exp_sub_sum_le_of_pos x (n := 5) (by decide)

end

end FQFP
