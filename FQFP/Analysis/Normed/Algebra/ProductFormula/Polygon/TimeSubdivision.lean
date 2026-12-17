/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Time subdivision and order selection for the polygon formula

The ceiling of the normalized evolution time contributes one full interval even
when that time is arbitrarily short. Multiplication by the per-interval cost
therefore retains both the quadratic and the four-thirds powers of the order.
-/

@[expose] public noncomputable section

namespace TrotterError

/-- Number of equal intervals for the norm branch, with norm threshold one. -/
def polygonIntervals (s : ℝ) (q : ℕ) : ℕ := ⌈s / (q : ℝ) ^ (2 / 3 : ℝ)⌉₊

/-- Positive time and norm give at least one interval, each within the norm threshold. -/
theorem polygonIntervals_spec {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 2 ≤ q) :
    0 < polygonIntervals s q ∧ s ≤ polygonIntervals s q * (q : ℝ) ^ (2 / 3 : ℝ) := by
  have h : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  exact ⟨Nat.ceil_pos.mpr (by positivity), (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)⟩

/-- Rounding up gives the additive quadratic term in the total cost. -/
theorem polygonIntervals_mul_sq_le {s : ℝ} (hs : 0 ≤ s) {q : ℕ} (hq : 2 ≤ q) :
    (polygonIntervals s q : ℝ) * (q : ℝ) ^ 2 ≤ s * (q : ℝ) ^ (4 / 3 : ℝ) + (q : ℝ) ^ 2 := by
  have h : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (div_nonneg hs (Real.rpow_nonneg h.le (2 / 3)))).le (sq_nonneg (q : ℝ))).trans_eq
  rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_sub h]
  norm_num

/-- Accuracy scale for relative error ratio `y = α t / (λ ε)`. -/
def polygonAccuracy (y : ℝ) := max 2 (Real.log y)

/-- An integral order absorbing the fixed error prefactor. -/
def polygonPrecisionOrder (E y : ℝ) : ℕ := ⌈polygonAccuracy y + Real.log E⌉₊

/-- The selected order suppresses the prescribed relative error ratio. -/
theorem polygonPrecisionOrder_spec {E y : ℝ} (hE : 1 ≤ E) (hy : 0 < y) :
    2 ≤ polygonPrecisionOrder E y ∧ E * y ≤ (4 : ℝ) ^ polygonPrecisionOrder E y := by
  let q := polygonPrecisionOrder E y
  have h := Nat.le_ceil (polygonAccuracy y + Real.log E)
  change _ ≤ (q : ℝ) at h
  have hL : (2 : ℝ) ≤ polygonAccuracy y := le_max_left ..
  have hY : Real.log y ≤ polygonAccuracy y := le_max_right ..
  have hlog := Real.log_nonneg hE
  constructor
  · exact_mod_cast (show (2 : ℝ) ≤ q by linarith)
  · calc
      E * y = Real.exp (Real.log y + Real.log E) := by
        rw [Real.exp_add, Real.exp_log hy, Real.exp_log (by linarith : 0 < E), mul_comm]
      _ ≤ Real.exp (q : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 ^ q := by rw [← Real.exp_natCast_mul]; simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

/-- Arity-independent conversion from selected order to the logarithmic accuracy scale. -/
def polygonOrderCostFactor (E : ℝ) : ℝ :=
  (2 + Real.log E) ^ 2 * (1 + Real.log (2 + Real.log E) / Real.log 2) ^ 2

/-- Order selection changes the rounded work bound by a constant depending only on `E`. -/
theorem polygonPrecisionOrder_cost (E : ℝ) (hE : 1 ≤ E) :
    0 < polygonOrderCostFactor E ∧ ∀ (s y : ℝ), 0 ≤ s →
      let q : ℝ := polygonPrecisionOrder E y
      let L := polygonAccuracy y
      (s * q ^ (4 / 3 : ℝ) + q ^ 2) * Real.log q ^ 2 ≤
        polygonOrderCostFactor E * ((s * L ^ (4 / 3 : ℝ) + L ^ 2) * Real.log L ^ 2) := by
  let B := 2 + Real.log E
  let D := 1 + Real.log B / Real.log 2
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.log_nonneg hE]
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 1 ≤ D := by dsimp [D]; linarith [div_nonneg (Real.log_nonneg hB) h₂.le]
  change 0 < B ^ 2 * D ^ 2 ∧ _
  refine ⟨by positivity [zero_lt_one.trans_le hB, zero_lt_one.trans_le hD], ?_⟩
  intro s y hs
  let L := polygonAccuracy y
  let q : ℝ := polygonPrecisionOrder E y
  have hL : 2 ≤ L := le_max_left ..
  have hL₀ : 0 < L := by linarith
  have hQ : L + Real.log E ≤ q := Nat.le_ceil _
  have hq₁ : 1 ≤ q := by linarith [Real.log_nonneg hE]
  have hq : q ≤ B * L := by
    have hc := (Nat.ceil_lt_add_one (a := L + Real.log E) (by linarith [Real.log_nonneg hE])).le
    change q ≤ L + Real.log E + 1 at hc
    dsimp only [B]
    nlinarith [mul_nonneg (Real.log_nonneg hE) (show 0 ≤ L - 1 by linarith)]
  have hp : q ^ (4 / 3 : ℝ) ≤ B ^ 2 * L ^ (4 / 3 : ℝ) := by
    apply (Real.rpow_le_rpow (by linarith) hq (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans
    rw [Real.mul_rpow (by linarith) hL₀.le]
    gcongr
    rw [← Real.rpow_natCast B 2]
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  have hl : Real.log q ≤ D * Real.log L := by
    apply (Real.log_le_log (by linarith) hq).trans
    rw [Real.log_mul (by linarith) hL₀.ne']
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hL)
      (div_nonneg (Real.log_nonneg hB) h₂.le)
    dsimp only [D]
    rw [div_mul_cancel₀ _ h₂.ne'] at hh
    linarith
  change (s * q ^ _ + q ^ 2) * Real.log q ^ 2 ≤ _
  calc
    _ ≤ (s * (B ^ 2 * L ^ (4 / 3 : ℝ)) + (B * L) ^ 2) * (D * Real.log L) ^ 2 := by
      gcongr
    _ = _ := by change _ = B ^ 2 * D ^ 2 * _; ring

end TrotterError
