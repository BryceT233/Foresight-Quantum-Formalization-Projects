/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Density

/-!
# Compressing a finite sweep into a unit clock interval

The change of clock has zero speed at both ends. Its speed times the
integrable correction envelope is bounded independently of the cutoff time.
-/

@[expose] public noncomputable section

namespace TrotterError

open Real

/-- Smooth unit-interval clock with zero speed at both endpoints. -/
def cosineClock (t : ℝ) : ℝ := (1 - cos (π * t)) / 2

private theorem cosineClock_mem (t : ℝ) : cosineClock t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [cosineClock, Set.mem_Icc]
  constructor <;> linarith [cos_le_one (π * t), neg_one_le_cos (π * t)]

private theorem hasDerivAt_cosineClock (t : ℝ) :
    HasDerivAt cosineClock (π * sin (π * t) / 2) t := by
  apply ((((hasDerivAt_id t).const_mul π).cos.const_sub 1).div_const 2).congr_deriv
  dsimp
  ring

/-- Smooth traversal of the finite auxiliary interval from zero to the cutoff `T`. -/
def compactSweepClock (T t : ℝ) : ℝ := -log (1 - (1 - exp (-T)) * cosineClock t)

/-- Speed of the compressed sweep clock. -/
def compactSweepSpeed (T t : ℝ) : ℝ :=
  (π * sin (π * t) / 2) * (1 - exp (-T)) / (1 - (1 - exp (-T)) * cosineClock t)

private theorem clockDenom_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    1 - (1 - exp (-T)) * cosineClock t ∈ Set.Icc (exp (-T)) 1 := by
  have he : exp (-T) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc := cosineClock_mem t
  exact ⟨by linarith [mul_le_of_le_one_right (sub_nonneg.mpr he) hc.2],
    by linarith [mul_nonneg (sub_nonneg.mpr he) hc.1]⟩

/-- The clock always lies inside the retained auxiliary interval. -/
theorem compactSweepClock_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    compactSweepClock T t ∈ Set.Icc (0 : ℝ) T := by
  have hh := clockDenom_mem hT t
  have he := log_le_log (exp_pos _) hh.1
  rw [log_exp] at he
  exact ⟨neg_nonneg.mpr (log_nonpos ((exp_pos _).le.trans hh.1) hh.2), by
    dsimp only [compactSweepClock]; linarith⟩

/-- The compressed clock has the prescribed speed. -/
theorem hasDerivAt_compactSweepClock {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    HasDerivAt (compactSweepClock T) (compactSweepSpeed T t) t := by
  have hp := (exp_pos _).trans_le (clockDenom_mem hT t).1
  have hd := (((hasDerivAt_cosineClock t).const_mul (1 - exp (-T))).const_sub 1).log hp.ne'
  apply hd.neg.congr_deriv
  dsimp only [compactSweepSpeed]
  ring

/-- The compressed speed is continuous, including at the endpoints. -/
theorem continuous_compactSweepSpeed {T : ℝ} (hT : 0 ≤ T) : Continuous (compactSweepSpeed T) := by
  have hc : Continuous cosineClock := continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_cosineClock t).continuousAt
  unfold compactSweepSpeed
  apply Continuous.div
  · fun_prop
  · exact continuous_const.sub (continuous_const.mul hc)
  · exact fun t ↦ ((exp_pos _).trans_le (clockDenom_mem hT t).1).ne'

/-- Endpoint clock values and vanishing endpoint speeds for pasting consecutive sweeps. -/
theorem compactSweepClock_endpoints (T : ℝ) :
    compactSweepClock T 0 = 0 ∧ compactSweepClock T 1 = T ∧
      compactSweepSpeed T 0 = 0 ∧ compactSweepSpeed T 1 = 0 := by
  simp [compactSweepClock, cosineClock, compactSweepSpeed]

/-- Uniform envelope for a swept correction after compression, for all cutoff times. -/
theorem abs_compactSweepSpeed_mul_sweepWeight_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    |compactSweepSpeed T t| * sweepWeight (compactSweepClock T t) ≤ 2 * π := by
  let d := 1 - (1 - exp (-T)) * cosineClock t
  have hd : 0 < d := (exp_pos _).trans_le (clockDenom_mem hT t).1
  have he : 0 ≤ 1 - exp (-T) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hs : |sin (π * t)| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _, sin_le_one _⟩
  have harg : exp (compactSweepClock T t) = 1 / d := by
    rw [compactSweepClock, exp_neg, exp_log hd, one_div]
  let W := sweepWeight (compactSweepClock T t)
  have hW : 0 ≤ W := sweepWeight_nonneg _
  have hbound : 1 / d * W ≤ 4 := by
    change 1 / d * exp (-(exp (compactSweepClock T t)) / 4) ≤ 4
    rw [harg, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (1 / d / 4)]
  change |(π * sin (π * t) / 2) * (1 - exp (-T)) / d| * W ≤ _
  rw [abs_div, abs_mul, abs_div, abs_mul, abs_of_nonneg pi_pos.le, abs_of_nonneg he,
    abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = π / 2 * (|sin (π * t)| * (1 - exp (-T))) * (1 / d * W) := by ring
    _ ≤ π / 2 * 1 * 4 := by
      gcongr
      exact (mul_le_of_le_one_left he hs).trans (by linarith [exp_pos (-T)])
    _ = _ := by ring

end TrotterError
