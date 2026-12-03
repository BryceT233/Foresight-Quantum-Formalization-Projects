/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Density

/-!
# Scalar coefficients in nested clock brackets

After the first multiplication term, taking a bracket either differentiates its scalar
coefficient or multiplies it by the clock density. A Cauchy disk is consumed only on
differentiation. The resulting bound is uniform over the disk of radius one eighth.
-/

@[expose] public noncomputable section

namespace TrotterError

open Real

/-- Scalar factor of a term obtained by repeatedly bracketing clock fields. -/
inductive ClockCoefficient where
  /-- The multiplication term of one field. -/
  | density
  /-- Differentiate the scalar factor of the preceding bracket. -/
  | derivative (p : ClockCoefficient)
  /-- Add a physical generator to the commutator. -/
  | multiply (p : ClockCoefficient)

namespace ClockCoefficient

/-- Number of physical generators. -/
def degree : ClockCoefficient → ℕ
  | .density => 1
  | .derivative p => p.degree
  | .multiply p => p.degree + 1

/-- Number of differentiations. -/
def derivatives : ClockCoefficient → ℕ
  | .density => 0
  | .derivative p => p.derivatives + 1
  | .multiply p => p.derivatives

/-- Complex coefficient function. -/
def eval : ClockCoefficient → ℂ → ℂ
  | .density => sweepDensity
  | .derivative p => deriv p.eval
  | .multiply p => fun z ↦ sweepDensity z * p.eval z

/-- The coefficient functions are entire. -/
theorem differentiable_eval (p : ClockCoefficient) : Differentiable ℂ p.eval := by
  induction p with
  | density => exact differentiable_sweepDensity
  | derivative p ih => exact ih.deriv
  | multiply p ih => exact differentiable_sweepDensity.mul ih

/-- Each derivative uses a disk of radius `h`; each multiplication costs a uniform density bound.
One copy of the real-time envelope is retained throughout. -/
theorem norm_eval_le_of_radius (p : ClockCoefficient) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {u : ℂ} (hu : ‖u - s‖ + p.derivatives * h ≤ 1 / 4) :
    ‖p.eval u‖ ≤ (4 * exp (1 / 4)) ^ p.degree * h⁻¹ ^ p.derivatives * sweepWeight s := by
  induction p generalizing u with
  | density =>
    simpa [eval, degree, derivatives] using
      norm_sweepDensity_le s (z := u) (by simpa [derivatives] using hu)
  | derivative p ih =>
    simp only [derivatives, Nat.cast_add_one] at hu
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := p.eval) hh
      p.differentiable_eval.diffContOnCl (c := u) (C := _)
      (fun z hz ↦ ih (u := z) (by
        have ht := norm_sub_le_norm_sub_add_norm_sub z u (s : ℂ)
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        linarith))
    exact hc.trans_eq (by simp only [degree, derivatives, pow_succ, div_eq_mul_inv]; ring)
  | multiply p ih =>
    simp only [derivatives] at hu
    have hbound := norm_sweepDensity_le s (z := u)
      (by linarith [mul_nonneg (Nat.cast_nonneg p.derivatives) hh.le])
    have hw : sweepWeight s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [exp_pos s])
    have hg : ‖sweepDensity u‖ ≤ 4 * exp (1 / 4) :=
      hbound.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (mul_one _))
    simpa only [eval, norm_mul, degree, derivatives, pow_succ, mul_assoc, mul_left_comm, mul_comm]
      using mul_le_mul hg (ih hu) (norm_nonneg _) (by positivity)

/-- On the fixed disk the cost of differentiation is at most exponential in the order
times the factorial of the number of derivatives. -/
theorem norm_eval_le (p : ClockCoefficient) (s : ℝ) {u : ℂ} (hu : ‖u - s‖ ≤ 1 / 8) :
    ‖p.eval u‖ ≤ (4 * exp (1 / 4)) ^ p.degree *
      (8 * exp 1) ^ p.derivatives * exp 1 * p.derivatives.factorial * sweepWeight s := by
  let k := p.derivatives
  let h := (8 * ((k : ℝ) + 1))⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : ((k : ℝ) + 1) * h = 1 / 8 := by dsimp [h]; field_simp
  have hrad : ‖u - s‖ + p.derivatives * h ≤ 1 / 4 := by
    change ‖u - s‖ + (k : ℝ) * h ≤ _
    linarith
  have he := Real.pow_div_factorial_le_exp ((k : ℝ) + 1) (by positivity) k
  have hek : exp (k : ℝ) = exp 1 ^ k := by simp
  rw [div_le_iff₀ (by positivity), Real.exp_add, hek] at he
  have hp : h⁻¹ ^ k ≤ (8 * exp 1) ^ k * exp 1 * k.factorial := by
    dsimp only [h]
    rw [inv_inv, mul_pow, mul_pow]
    calc
      _ ≤ (8 : ℝ) ^ k * (exp 1 ^ k * exp 1 * k.factorial) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  calc
    _ ≤ _ := p.norm_eval_le_of_radius s hh hrad
    _ ≤ _ := by
      change _ * h⁻¹ ^ k * _ ≤ _
      calc
        _ ≤ (4 * exp (1 / 4)) ^ p.degree *
            ((8 * exp 1) ^ k * exp 1 * k.factorial) * sweepWeight s := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
            (exp_pos _).le
        _ = _ := by dsimp [k]; ring

end ClockCoefficient

end TrotterError
