/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Complex.VanishingOrder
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
  have hsub : Ioo (0 : ℝ) x ⊆ Ioo 0 R := Ioo_subset_Ioo_right hx.2
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, M / R ^ n * t ^ n := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hx.1 (hP.mono (Icc_subset_Icc_right hx.2))
        (hd.mono hsub) _ ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
      apply ae_of_all
      intro t ht
      have hball : (t : ℂ) ∈ closedBall 0 R := by
        simpa [mem_closedBall, Real.norm_of_nonneg ht.1.le] using (hsub ht).2.le
      apply (hs t (hsub ht)).trans
      simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le] using
        norm_le_of_pow_smul_on_closedBall hR hG hzero hM hball
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_pow]
      field_simp
      ring

end TrotterError
