/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Integrating the order of a holomorphic speed bound

The removable quotient at the origin encodes the order of vanishing. A disk bound
on the speed then gives the reciprocal order in the real displacement estimate
of `lem:real-step-product`.
-/

public section

open Set Metric MeasureTheory

namespace TrotterError

/-- If the speed of a real path is bounded by the norm of an analytic observable
with a zero of order at least `n`, integrating the disk estimate gains `1 / (n + 1)`.
The bound holds at the endpoint of the disk as well. -/
theorem norm_sub_le_of_analytic_speed {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {P : ℝ → A} {Ψ G : ℂ → E} {R M : ℝ}
    (hR : 0 < R) (n : ℕ) (hG : DiffContOnCl ℂ G (ball 0 R))
    (hzero : ∀ z ∈ closedBall 0 R, Ψ z = z ^ n • G z)
    (hM : ∀ z ∈ sphere 0 R, ‖Ψ z‖ ≤ M)
    (hP : ContinuousOn P (Icc 0 R)) (hd : DifferentiableOn ℝ P (Ioo 0 R))
    (hs : ∀ t ∈ Ioo 0 R, ‖deriv P t‖ ≤ ‖Ψ t‖) {x : ℝ} (hx : x ∈ Icc 0 R) :
    ‖P x - P 0‖ ≤ M * R / (n + 1) * (x / R) ^ (n + 1) := by
  have hb (z : ℂ) (hz : z ∈ ball 0 R) : ‖G z‖ ≤ M / R ^ n := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG _ (subset_closure hz)
    intro w hw
    have hw' := frontier_ball_subset_sphere hw
    have hh := hM w hw'
    rw [hzero w (sphere_subset_closedBall hw'), norm_smul, norm_pow,
      show ‖w‖ = R by simpa [mem_sphere] using hw'] at hh
    exact (le_div_iff₀ (pow_pos hR n)).mpr ((mul_comm ..).trans_le hh)
  have hsub : Ioo (0 : ℝ) x ⊆ Ioo 0 R := Ioo_subset_Ioo_right hx.2
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, M / R ^ n * t ^ n := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hx.1 (hP.mono (Icc_subset_Icc_right hx.2))
        (hd.mono hsub) _ ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
      apply ae_of_all
      intro t ht
      have hball : (t : ℂ) ∈ ball 0 R := by
        simpa [mem_ball, Real.norm_eq_abs, abs_of_pos ht.1] using (hsub ht).2
      apply (hs t (hsub ht)).trans
      rw [hzero _ (ball_subset_closedBall hball), norm_smul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _ hball) (pow_nonneg ht.1.le _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_pow]
      field_simp
      ring

end TrotterError
