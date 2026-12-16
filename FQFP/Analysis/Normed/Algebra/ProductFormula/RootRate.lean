/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Step thresholds for power-law errors

Taking a positive integer power preserves order on nonnegative reals. This gives
an exact threshold even when the time scale or the error coefficient vanishes.
-/

@[expose] public noncomputable section

namespace TrotterError

/-- Threshold on the positive denominator of a term `u / R ^ p` at tolerance `ε`. -/
def rootRate (u ε : ℝ) (p : ℕ) : ℝ := (u / ε) ^ ((p : ℝ)⁻¹)

/-- Scale the step threshold by the nonnegative time scale `x` of the simulation. -/
lemma mul_rootRate_le_iff {x u ε R : ℝ} {p : ℕ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hε : 0 < ε)
    (hR : 0 < R) (hp : 0 < p) :
    x * rootRate u ε p ≤ R ↔ x ^ p * u / R ^ p ≤ ε := by
  have h := div_nonneg hu hε.le
  rw [rootRate, ← pow_le_pow_iff_left₀ (mul_nonneg hx (Real.rpow_nonneg h _)) hR.le hp.ne',
    mul_pow, Real.rpow_inv_natCast_pow h hp.ne', ← mul_div_assoc, div_le_comm₀ hε (pow_pos hR p)]

/-- A positive step count meets the threshold exactly when the error is within tolerance. -/
lemma rootRate_le_iff {u ε R : ℝ} {p : ℕ} (hu : 0 ≤ u) (hε : 0 < ε) (hR : 0 < R) (hp : 0 < p) :
    rootRate u ε p ≤ R ↔ u / R ^ p ≤ ε := by
  simpa only [one_pow, one_mul] using mul_rootRate_le_iff zero_le_one hu hε hR hp

end TrotterError
