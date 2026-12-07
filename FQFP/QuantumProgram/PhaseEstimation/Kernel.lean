/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases

/-!
# Ideal binary phase readout

Phase is measured in turns. The inverse Fourier amplitude on an eigenstate is a normalized
geometric sum. Splitting it into even and odd powers gives the semiclassical feedback law.
-/

@[expose] public section

namespace QuantumProgram.PhaseEstimation

noncomputable section

open Finset

/-- Unit complex phase at `x` turns. -/
def turn (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

lemma norm_turn (x : ℝ) : ‖turn x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  simp [turn, mul_add, Complex.exp_add]

lemma turn_int (k : ℤ) : turn k = 1 := by
  unfold turn
  convert Complex.exp_int_mul_two_pi_mul_I k using 2; push_cast; ring

lemma turn_sub_int (x : ℝ) (k : ℤ) : turn (x - k) = turn x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, turn_add, turn_int, mul_one]

lemma turn_neg_half : turn (-(1 / 2)) = -1 := by
  unfold turn
  convert Complex.exp_neg_pi_mul_I using 2; push_cast; ring

/-- Inverse-DFT amplitude at a phase displacement in turns on a register of size `q`. -/
def kernel (q : ℕ) (x : ℝ) : ℂ := (∑ k ∈ range q, turn x ^ k) / q

lemma kernel_sub_int (q : ℕ) (x : ℝ) (k : ℤ) : kernel q (x - k) = kernel q x := by
  simp only [kernel, turn_sub_int]

lemma kernel_zero {q : ℕ} (hq : 0 < q) : kernel q 0 = 1 := by
  simp [kernel, turn, Nat.ne_zero_of_lt hq]

private lemma geom_even_odd (z : ℂ) (n : ℕ) :
    ∑ k ∈ range (2 * n), z ^ k = (∑ k ∈ range n, (z ^ 2) ^ k) * (1 + z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, ← pow_mul, pow_succ]
    ring

lemma kernel_double (n : ℕ) (x : ℝ) :
    kernel (2 * n) x = kernel n (2 * x) * ((1 + turn x) / 2) := by
  have ht : turn (2 * x) = turn x ^ 2 := by rw [two_mul, turn_add, pow_two]
  simp only [kernel, geom_even_odd, ht, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Coherent readout probability for integer outcome `y`, periodic in the register size. -/
def readout (q : ℕ) (φ : ℝ) (y : ℤ) : ℝ := ‖kernel q (φ - y / q)‖ ^ 2

/-- A classical feedback step subtracts the known low-bit fraction and applies the final Hadamard.
The new bit selects the sum or difference of the two amplitudes. -/
def bitAmplitude (x : ℝ) (b : Fin 2) : ℂ := (1 + (if b = 0 then 1 else -1) * turn x) / 2

/-- The probability factors into the earlier transcript and the conditional final bit. -/
theorem readout_feedback {n : ℕ} (hn : 0 < n) (φ : ℝ) (r : ℕ) (b : Fin 2) :
    readout (2 * n) φ (r + (b : ℕ) * n : ℕ) =
      readout n (2 * φ) r * ‖bitAmplitude (φ - r / (2 * n)) b‖ ^ 2 := by
  let x := φ - r / (2 * n)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hshift : φ - ((r + b.val * n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = x - (b.val : ℝ) / 2 := by
    dsimp [x]
    push_cast
    field_simp
    ring
  have hphase : 2 * x = 2 * φ - r / n := by
    dsimp [x]
    field_simp
  have hdouble : 2 * (x - (b.val : ℝ) / 2) = (2 * φ - r / n) - (b.val : ℤ) := by
    rw [mul_sub, hphase, Int.cast_natCast]
    ring
  have hbit : (1 + turn (x - (b.val : ℝ) / 2)) / 2 = bitAmplitude x b := by
    fin_cases b
    · simp [bitAmplitude]
    · simp [bitAmplitude, sub_eq_add_neg, turn_add,
        show turn (-(2 : ℝ)⁻¹) = -1 by simpa using turn_neg_half]
  simp only [readout, Int.cast_natCast, hshift, kernel_double (n := n)]
  rw [hdouble, kernel_sub_int, hbit, norm_mul, mul_pow]

lemma bit_probability_sum (x : ℝ) :
    ‖bitAmplitude x 0‖ ^ 2 + ‖bitAmplitude x 1‖ ^ 2 = 1 := by
  have h := Complex.sq_norm (turn x)
  rw [norm_turn, one_pow] at h
  simp [bitAmplitude, div_pow, Complex.sq_norm, Complex.normSq_add, ← h]
  ring

/-- Iterating the binary readout defines a normalized measurement law. -/
theorem sum_readout (m : ℕ) (φ : ℝ) : ∑ r ∈ range (2 ^ m), readout (2 ^ m) φ r = 1 := by
  induction m generalizing φ with
  | zero => simp [readout, kernel, turn]
  | succ m ih =>
    let n := 2 ^ m
    have hn : 0 < n := by dsimp [n]; positivity
    rw [pow_succ', two_mul, sum_range_add]
    simp only [← two_mul]
    change (∑ r ∈ range n, readout (2 * n) φ r) +
      (∑ r ∈ range n, readout (2 * n) φ (n + r : ℕ)) = 1
    rw [← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun r _ => ?_) (ih (2 * φ))
    have h₀ := readout_feedback hn φ r 0
    have h₁ := readout_feedback hn φ r 1
    simp only [Fin.val_zero, zero_mul, add_zero] at h₀
    simp only [Fin.val_one, one_mul, Nat.add_comm r n] at h₁
    rw [h₀, h₁, ← mul_add, bit_probability_sum, mul_one]

/-- Pointwise off-grid tail bound for a signed displacement no larger than half a turn. -/
theorem kernel_sq_le {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x ≠ 0) (hw : |x| ≤ 1 / 2) :
    ‖kernel q x‖ ^ 2 ≤ 1 / (4 * ((q : ℝ) * |x|) ^ 2) := by
  have hπ := Real.pi_pos
  have hj := Real.mul_abs_le_abs_sin (x := Real.pi * x) (by
    rw [abs_mul, abs_of_pos hπ]; nlinarith)
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at hj
  have hchord : 4 * |x| ≤ ‖turn x - 1‖ := by
    rw [turn, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let a := ∑ k ∈ range q, turn x ^ k
  have hprod : ‖a‖ * ‖turn x - 1‖ ≤ 2 := by
    rw [← norm_mul, show a * (turn x - 1) = turn x ^ q - 1 from geom_sum_mul _ _]
    exact (norm_sub_le ..).trans_eq (by norm_num [norm_turn])
  have ha := (mul_le_mul_of_nonneg_left hchord (norm_nonneg a)).trans hprod
  have hb : ‖kernel q x‖ ≤ 1 / (2 * (q : ℝ) * |x|) := by
    rw [kernel, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
    change ‖a‖ * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg q)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  ring

end

end QuantumProgram.PhaseEstimation
