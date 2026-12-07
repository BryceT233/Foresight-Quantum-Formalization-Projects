/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Schedule
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complex estimates for the sweep clock

The density of the auxiliary time map extends to an entire function. Its derivatives
on disks about real times admit a common integrable envelope, as used in the coefficient
estimates in *Product Formulae with Exponentially Improved Overhead*.
-/

@[expose] public noncomputable section

namespace TrotterError

open Real MeasureTheory

/-- Entire extension of the derivative of the sweep time map. -/
def sweepDensity (z : ℂ) : ℂ := Complex.exp (1 + z - Complex.exp z)

/-- The envelope controlling the clock and its derivatives near real auxiliary time. -/
def sweepWeight (s : ℝ) : ℝ := exp (-(exp s) / 4)

/-- The clock envelope is positive at every real clock. -/
theorem sweepWeight_pos (s : ℝ) : 0 < sweepWeight s := exp_pos _

/-- The clock envelope is nonnegative. -/
theorem sweepWeight_nonneg (s : ℝ) : 0 ≤ sweepWeight s := (sweepWeight_pos s).le

/-- The clock envelope is bounded by one. -/
theorem sweepWeight_le_one (s : ℝ) : sweepWeight s ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [exp_pos s])

/-- The clock envelope decreases as the auxiliary clock advances. -/
theorem antitone_sweepWeight : Antitone sweepWeight := by
  intro x y hxy
  apply exp_le_exp.mpr
  gcongr

/-- The sweep clock has the stated physical time density. -/
theorem hasDerivAt_sweepTime (s : ℝ) :
    HasDerivAt sweepTime (sweepDensity s).re s := by
  have he := ((Real.hasDerivAt_exp s).const_sub 1).exp.const_sub 1
  have hg : sweepDensity s = ((exp (1 + s - exp s) : ℝ) : ℂ) := by
    simp [sweepDensity]
  rw [hg, Complex.ofReal_re, show 1 + s - exp s = (1 - exp s) + s by ring, Real.exp_add,
    show sweepTime = fun x ↦ 1 - exp (1 - exp x) from rfl]
  simpa using he

/-- Holomorphy in the complex auxiliary clock. -/
theorem differentiable_sweepDensity : Differentiable ℂ sweepDensity := by
  unfold sweepDensity
  fun_prop

/-- The clock envelope is integrable over the positive auxiliary half-line. -/
theorem integrableOn_sweepWeight : IntegrableOn sweepWeight (Set.Ioi 0) := by
  have h := integrableOn_exp_neg_Ioi 0
  apply (h.const_mul (exp 4)).mono' (by fun_prop [sweepWeight])
  filter_upwards with s
  rw [Real.norm_of_nonneg (sweepWeight_nonneg s), sweepWeight, ← exp_add]
  apply exp_le_exp.mpr
  have hquad := fun hs : 0 ≤ s ↦ Real.pow_div_factorial_le_exp s hs 2
  by_cases hs : 0 ≤ s
  · have hb := hquad hs
    norm_num [Nat.factorial] at hb
    nlinarith [sq_nonneg (s - 4)]
  · linarith [Real.exp_pos s]

/-- Bound on the larger disk used for Cauchy estimates. -/
theorem norm_sweepDensity_le (s : ℝ) {z : ℂ} (hz : ‖z - s‖ ≤ 1 / 4) :
    ‖sweepDensity z‖ ≤ 4 * exp (1 / 4) * sweepWeight s := by
  have h₁ := (Complex.abs_re_le_norm (z - s)).trans hz
  have h₂ := (Complex.abs_im_le_norm (z - s)).trans hz
  simp only [Complex.sub_re, Complex.ofReal_re, abs_le] at h₁
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_le] at h₂
  have hr : exp s * (3 / 4) ≤ exp z.re := by
    calc
      _ ≤ exp s * exp (-(1 / 4)) := by
        gcongr
        linarith [Real.add_one_le_exp (-(1 / 4))]
      _ = exp (s + -(1 / 4)) := (exp_add ..).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hc : (2 / 3 : ℝ) ≤ cos z.im := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im),
      mul_nonneg (by linarith : 0 ≤ 1 / 4 - z.im) (by linarith : 0 ≤ 1 / 4 + z.im)]
  have he : exp s / 2 ≤ (Complex.exp z).re := by
    rw [Complex.exp_re]
    nlinarith [mul_le_mul hr hc (by norm_num) (exp_pos _).le]
  rw [sweepDensity, Complex.norm_exp, Complex.sub_re, Complex.add_re, Complex.one_re,
    sweepWeight]
  calc
    _ ≤ exp (1 / 4 - exp s / 4) * exp (1 + s - exp s / 4) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith
    _ ≤ exp (1 / 4 - exp s / 4) * 4 := by
      gcongr
      have h := Real.add_one_le_exp (exp s / 4 - 1)
      have hp : exp s ≤ 4 * exp (exp s / 4 - 1) := by linarith
      have hh := mul_le_mul_of_nonneg_right hp (exp_pos (1 - exp s / 4)).le
      simpa only [mul_assoc, ← exp_add, show exp s / 4 - 1 + (1 - exp s / 4) = 0 by ring,
        exp_zero, mul_one, show s + (1 - exp s / 4) = 1 + s - exp s / 4 by ring] using hh
    _ = _ := by rw [sub_eq_add_neg, exp_add, neg_div]; ring

/-- The clock speed is uniformly bounded on the larger disk. -/
theorem norm_sweepDensity_le_four_mul_exp (s : ℝ) {z : ℂ} (hz : ‖z - s‖ ≤ 1 / 4) :
    ‖sweepDensity z‖ ≤ 4 * exp (1 / 4) :=
  (norm_sweepDensity_le s hz).trans (mul_le_of_le_one_right (by positivity) (sweepWeight_le_one s))

/-- All clock derivatives have factorial growth and the same double-exponential envelope. -/
theorem norm_iteratedDeriv_sweepDensity_le (s : ℝ) {u : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) (n : ℕ) :
    ‖iteratedDeriv n sweepDensity u‖ ≤
      n.factorial * (4 * exp (1 / 4) * sweepWeight s) / (1 / 8 : ℝ) ^ n := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
    differentiable_sweepDensity.diffContOnCl
  intro z hz
  apply norm_sweepDensity_le
  have h := dist_triangle z u (s : ℂ)
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  simp only [dist_eq_norm] at h
  linarith

end TrotterError
