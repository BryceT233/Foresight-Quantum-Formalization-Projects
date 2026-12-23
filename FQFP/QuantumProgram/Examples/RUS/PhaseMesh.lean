/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.ThreeFifths
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A finite covering by forward powers of the corrected phase

Dirichlet approximation supplies a short word with a small nonzero displacement.
The integral numerator of its sine bounds the number of copies needed to sweep
a full circle in either orientation.
-/

@[expose] public section

open Complex

namespace QuantumProgram.ThreeFifths

/-- Conservative maximum number of forward phase instructions at resolution N. -/
def limit (N : ℕ) : ℕ := N * (8 * 5 ^ N)

private theorem integral_coords (k : ℕ) :
    ∃ x y : ℤ, (5 : ℝ) ^ k * Real.cos (k * angle) = x ∧
      (5 : ℝ) ^ k * Real.sin (k * angle) = y := by
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, y, hx, hy⟩ := ih
    refine ⟨3 * x - 4 * y, 4 * x + 3 * y, ?_, ?_⟩ <;>
      push_cast <;> rw [pow_succ, add_mul, one_mul] <;>
      simp only [Real.cos_add, Real.sin_add, cos_angle, sin_angle, ← hx, ← hy] <;> ring

private theorem separation {k N : ℕ} (hk : 0 < k) (hle : k ≤ N) (j : ℤ) :
    1 ≤ (5 : ℝ) ^ N * |k * angle - j * (2 * Real.pi)| := by
  obtain ⟨_, y, _, hy⟩ := integral_coords k
  have hn : Real.sin (k * angle) ≠ 0 := by
    intro hz
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
    apply irrational
    refine ⟨m / (2 * (k : ℚ)), ?_⟩
    push_cast
    field_simp
    linarith
  have hne : y ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hy
    exact (mul_ne_zero (by positivity) hn) hy
  calc
    1 ≤ |(y : ℝ)| := by exact_mod_cast (show 1 ≤ |y| by have := abs_pos.mpr hne; lia)
    _ = (5 : ℝ) ^ k * |Real.sin (k * angle - j * (2 * Real.pi))| := by
      rw [Real.sin_sub_int_mul_two_pi, ← hy, abs_mul, abs_of_pos (by positivity : 0 < (5 : ℝ) ^ k)]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hle) Real.abs_sin_le_abs
      (abs_nonneg _) (by positivity)

private theorem oriented (a d : ℝ) (hd : d ≠ 0) :
    ∃ j : ℤ, 0 ≤ (a - j * (2 * Real.pi)) / d ∧ |a - j * (2 * Real.pi)| ≤ 8 := by
  have ht := Real.two_pi_pos
  have he : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  rcases hd.lt_or_gt with h | h
  · have hu := (div_le_iff₀ ht).mp (Int.le_ceil (a / (2 * Real.pi)))
    have hl := (lt_div_iff₀ ht).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (a / (2 * Real.pi))))
    exact ⟨_, div_nonneg_of_nonpos (sub_nonpos.mpr hu) h.le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hu := (le_div_iff₀ ht).mp (Int.floor_le (a / (2 * Real.pi)))
    have hl := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (a / (2 * Real.pi)))
    exact ⟨_, div_nonneg (sub_nonneg.mpr hu) h.le, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem sweep {N : ℕ} {d : ℝ} (hd : 1 ≤ (5 : ℝ) ^ N * |d|) (a : ℝ) :
    ∃ (m : ℕ) (j : ℤ), m ≤ 8 * 5 ^ N ∧ |m * d - (a - j * (2 * Real.pi))| ≤ |d| := by
  have hn : d ≠ 0 := by rintro rfl; norm_num at hd
  obtain ⟨j, hj, hj'⟩ := oriented a d hn
  let x := a - j * (2 * Real.pi)
  let m := ⌊x / d⌋₊
  have hm : (m : ℝ) ≤ x / d := Nat.floor_le hj
  refine ⟨m, j, ?_, ?_⟩
  · have hb : (m : ℝ) ≤ 8 * 5 ^ N := by
      apply hm.trans
      rw [← abs_of_nonneg (show 0 ≤ x / d from hj), abs_div, div_le_iff₀ (abs_pos.mpr hn),
        mul_assoc]
      exact hj'.trans (le_mul_of_one_le_right (by norm_num) hd)
    exact_mod_cast hb
  · rw [show (m : ℝ) * d - x = (m - x / d) * d by field_simp,
      abs_mul, abs_of_nonpos (sub_nonpos.mpr hm)]
    apply mul_le_of_le_one_left (abs_nonneg _)
    linarith [show x / d < (m : ℝ) + 1 from Nat.lt_floor_add_one _]

/-- Phase factor of a one-qubit diagonal gate. -/
noncomputable def factor (x : ℝ) := exp (x * I)

private theorem period (x : ℝ) (j : ℤ) :
    factor (x - j * (2 * Real.pi)) = factor x := by
  simp only [factor, ofReal_sub, ofReal_mul, ofReal_intCast, ofReal_ofNat, sub_mul, exp_sub,
    mul_assoc (j : ℂ), exp_int_mul_two_pi_mul_I, div_one]

private theorem chord (x y : ℝ) : ‖factor x - factor y‖ ≤ |x - y| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rw [mul_comm I, ofReal_sub, sub_mul, exp_sub, div_sub_one (exp_ne_zero _), norm_div,
    norm_exp_ofReal_mul_I, div_one, Real.norm_eq_abs] at h
  exact h

/-- A forward power within chord distance 8/N of any point on the circle. -/
theorem mesh {N : ℕ} (hN : 0 < N) (a : ℝ) :
    ∃ k ≤ limit N, ‖factor (k * angle) - factor a‖ ≤ 8 / N := by
  let t := 2 * Real.pi
  obtain ⟨q, hq, hle, h⟩ := Real.exists_nat_abs_mul_sub_round_le (angle / t) hN
  let j := round (q * (angle / t))
  let d := q * angle - j * t
  have hd : |d| ≤ 8 / N := by
    have ht : 0 < t := Real.two_pi_pos
    rw [show d = (q * (angle / t) - j) * t by unfold d; field_simp,
      abs_mul, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_right h ht.le).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div₀ (by norm_num) (by unfold t; linarith [Real.pi_lt_four])
      (by positivity) (by linarith)
  obtain ⟨m, l, hm, ha⟩ := sweep (separation hq hle j) a
  refine ⟨q * m, Nat.mul_le_mul hle hm, ?_⟩
  rw [← period (((q * m : ℕ) : ℝ) * angle) (m * j), ← period a l]
  refine (chord _ _).trans ?_
  push_cast
  rw [show (q : ℝ) * m * angle - m * j * (2 * Real.pi) = m * d by unfold d t; ring]
  exact ha.trans hd

end QuantumProgram.ThreeFifths
