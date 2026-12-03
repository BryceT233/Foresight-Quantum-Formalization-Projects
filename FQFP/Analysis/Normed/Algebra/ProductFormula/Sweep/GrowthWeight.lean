/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CorrectionBound
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Evolution

/-!
# Growth weights of the modified sweep generator

The same clock-disk majorant applies to both the correction and its logarithmic
step derivative. All word degrees are retained in the exponential action weight.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset FQFP

private theorem factorial_le_three {n N : ℕ} (h : 3 ≤ n) (hn : n ≤ N) :
    n.factorial ≤ 6 * N ^ (n - 3) := by
  induction n, h using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ n h ih =>
    rw [Nat.factorial_succ, show n + 1 - 3 = (n - 3) + 1 by lia, pow_succ]
    exact (Nat.mul_le_mul hn (ih (by lia))).trans_eq (by ring)

/-- Homogeneous growth-weight budget of the collected correction, valid for any
exponential degree weight `c` with `2 exp(c) K ≤ 1`. -/
theorem sum_sweepWordCoefficient_growthWeight_le (m : ℕ) {q n : ℕ} (h₃ : 3 ≤ n)
    (hn : n ≤ 2 * q) {K c : ℝ} (hK : 0 ≤ K) (hc : 2 * Real.exp c * K ≤ 1)
    (s : ℝ) {u : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) :
    ∑ w ∈ sweepPhysicalWords m n, ‖sweepWordCoefficient m n w u‖ *
      (Real.exp (c * w.length) * w.length.factorial * (2 * K) ^ w.length) ≤
      (2 * sweepCoefficientBase m) ^ n * (4 * (q : ℝ)) ^ (n - 3) *
        (6 * (2 * Real.exp c * K) ^ 3) * sweepWeight s := by
  apply sum_sweepWordCoefficient_mul_le h₃ hn _ (by positivity) _ s hu
  intro w hw
  obtain ⟨hd, hd'⟩ := length_mem_sweepPhysicalWords hw
  have hh : (w.length.factorial : ℝ) ≤ 6 * (4 * (q : ℝ)) ^ (w.length - 3) := by
    exact_mod_cast factorial_le_three hd (show w.length ≤ 4 * q by lia)
  have he := Real.exp_nat_mul c w.length
  rw [mul_comm] at he
  rw [he]
  calc
    _ = (w.length.factorial : ℝ) * (2 * Real.exp c * K) ^ w.length := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ (6 * (4 * q) ^ (w.length - 3)) * (2 * Real.exp c * K) ^ 3 := by
      exact mul_le_mul hh (pow_le_pow_of_le_one (by positivity) hc hd) (by positivity)
        (by positivity)
    _ = _ := by ring

/-- Scalar majorant for the full correction and the insertion `δ ∂δ K`.
The factor `2j+2` also dominates the undifferentiated coefficient. -/
theorem sum_sweepCorrection_growthWeight_le (m q : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hqr : (2 * sweepCoefficientBase m) * (4 * q) * r ≤ 1 / 4)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 2 * Real.exp c * K ≤ 1)
    (s : ℝ) {u : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) :
    ∑ j ∈ range (q - 1), ((2 * j + 2 : ℕ) : ℝ) * r ^ (2 * j + 2) *
      ∑ w ∈ sweepPhysicalWords m (2 * j + 3), ‖sweepWordCoefficient m (2 * j + 3) w u‖ *
        (Real.exp (c * w.length) * w.length.factorial * (2 * K) ^ w.length) ≤
      4 * (2 * sweepCoefficientBase m) ^ 3 * (6 * (2 * Real.exp c * K) ^ 3) *
        r ^ 2 * sweepWeight s := by
  let C := 2 * sweepCoefficientBase m
  let W := 6 * (2 * Real.exp c * K) ^ 3
  let b := C ^ 3 * W * r ^ 2 * sweepWeight s
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (sweepCoefficientBase_pos _).le
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hμ : 0 ≤ sweepWeight s := (Real.exp_pos _).le
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ ∑ j ∈ range (q - 1), (2 * b) * (1 / 2 : ℝ) ^ j := by
      apply sum_le_sum
      intro j hj
      have hh := mem_range.mp hj
      have h := sum_sweepWordCoefficient_growthWeight_le m (n := 2 * j + 3) (by lia)
        (show 2 * j + 3 ≤ 2 * q by lia) hK hc s hu
      apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
      rw [Nat.add_sub_cancel]
      have hpow : ((2 * j + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * j) := by
        have hle := Nat.lt_two_pow_self (n := 2 * j + 1)
        exact_mod_cast (show 2 * j + 2 ≤ 2 * 2 ^ (2 * j) by rw [pow_succ'] at hle; lia)
      calc
        _ = ((2 * j + 2 : ℕ) : ℝ) * b * (C * (4 * q) * r) ^ (2 * j) := by
          simp only [b, C, W, pow_add, mul_pow]; ring
        _ ≤ (2 * 2 ^ (2 * j)) * b * (1 / 4 : ℝ) ^ (2 * j) := by
          gcongr
        _ = 2 * b * (1 / 2 : ℝ) ^ (2 * j) := by
          rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by lia)) (by positivity)
    _ ≤ (2 * b) * 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
                            (sum_geometric_two_le _) (by positivity)
    _ = _ := by dsimp only [b, C, W]; ring

end TrotterError
