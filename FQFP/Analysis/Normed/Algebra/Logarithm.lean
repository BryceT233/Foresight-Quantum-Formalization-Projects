/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.Coefficients
public import FQFP.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Exponential

public import FQFP.Analysis.Normed.Algebra.RealScalar

/-!
# Analysis of the Banach-algebra logarithm

Mathlib defines `NormedSpace.log` and `NormedSpace.logSeries` and proves their elementary
algebraic properties. On the open unit ball around `1`, the series converges, the logarithm
is analytic, and `exp (log x) = x`. The remainder bounds quantify the error of truncating the
series.

## Algebraic definitions

Imported from `FQFP.RingTheory.PowerSeries.Noncommutative.Coefficients`.

* `logCoeff n` is the rational coefficient `(-1)^(n+1)/n`.
* `logPartialSum 𝔸 n x` sums the log series over degrees strictly smaller than `n`.

## Main results

* `one_le_logSeries_radius` gives a radius of at least one when the scalar norm extends the
  rational norm. With `‖1‖ = 1`, `logSeries_radius_eq_one_of_normedAlgebra` gives equality.
* `log_hasFPowerSeriesOnBall` identifies `log` with its series on the open unit ball around `1`.
* `hasStrictFDerivAt_log_one` gives the identity as the strict derivative of `log` at `1`.
* `log_exp_of_norm_lt` proves `log (exp a) = a` for `‖a‖ < Real.log 2`.
* `exp_log_one_add` and `exp_log` use an ODE to prove `exp (log (1 + x)) = 1 + x` for `‖x‖ < 1`
  and `exp (log y) = y` for `‖y - 1‖ < 1`, respectively.
-/

@[expose] public section

open scoped RealScalar

open FormalMultilinearSeries Filter NormedSpace Topology
open scoped ENNReal

namespace FQFP

variable {𝔸 𝕂 : Type*}

/-! ### Additional lemmas for the formal multilinear series -/

section Series

variable [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
  [IsTopologicalRing 𝔸]

/-- Function form of `logSeries_apply_eq`. -/
theorem logSeries_apply_eq' (x : 𝔸) :
    (fun n => logSeries 𝕂 𝔸 n fun _ => x)
      = fun n : ℕ => ((-1 : 𝕂) ^ (n + 1) / n) • x ^ n :=
  funext (logSeries_apply_eq x)

/-- **The linear term is `x`.** -/
@[simp]
theorem logSeries_apply_one (x : 𝔸) : (logSeries 𝕂 𝔸 1 fun _ => x) = x := by
  rw [logSeries_apply_eq]
  norm_num

/-- **The quadratic term is `-(1/2) • x^2`.** -/
@[simp]
theorem logSeries_apply_two (x : 𝔸) :
    (logSeries 𝕂 𝔸 2 fun _ => x) = (-(2 : 𝕂)⁻¹) • x ^ 2 := by
  rw [logSeries_apply_eq]
  norm_num [div_eq_mul_inv]

/-- A version of `logSeries_eq_logSeries_rat` for two arbitrary scalar fields. Counterpart of
`NormedSpace.expSeries_eq_expSeries`. -/
theorem logSeries_eq_logSeries {𝕂' : Type*} [Field 𝕂'] [Algebra 𝕂' 𝔸] (n : ℕ) (x : 𝔸) :
    (logSeries 𝕂 𝔸 n fun _ => x) = logSeries 𝕂' 𝔸 n fun _ => x := by
  rw [logSeries_apply_eq, logSeries_apply_eq, div_eq_mul_inv, div_eq_mul_inv, mul_smul,
    mul_smul, inv_natCast_smul_eq 𝕂 𝕂']
  rcases Nat.even_or_odd (n + 1) with h | h <;> simp [h.neg_one_pow]

end Series

/-! ### The radius of convergence

The scalar norm on a normed `ℚ`-algebra agrees with the rational norm on the coefficients.
This gives a single ratio test for both the rational series defining `log` and the real series
used in differentiation. -/

section Radius

variable [NontriviallyNormedField 𝕂] [NormedAlgebra ℚ 𝕂]

variable (𝕂) in
private lemma norm_logSeries_coeff_eq_inv (n : ℕ) :
    ‖((-1 : 𝕂) ^ (n + 1) / n)‖ = (n : ℝ)⁻¹ := by
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
    ← map_natCast (algebraMap ℚ 𝕂) n, norm_algebraMap', ← Rat.norm_cast_real,
    Rat.cast_natCast, Real.norm_natCast]

/-- The coefficients of the log series over `ℚ` have norm `1/n`. -/
theorem norm_logSeries_coeff (n : ℕ) : ‖((-1 : ℚ) ^ (n + 1) / n)‖ = (n : ℝ)⁻¹ :=
  norm_logSeries_coeff_eq_inv ℚ n

/-- The coefficients of the log series over `ℝ` have norm `1/n`. -/
theorem norm_logSeries_coeff_real (n : ℕ) : ‖((-1 : ℝ) ^ (n + 1) / n)‖ = (n : ℝ)⁻¹ :=
  norm_logSeries_coeff_eq_inv ℝ n

private lemma tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra :
    Tendsto (fun n : ℕ => ‖((-1 : 𝕂) ^ (n + 1) / n)‖ / ‖((-1 : 𝕂) ^ (n.succ + 1) / n.succ)‖)
      atTop (𝓝 1) := by
  simp_rw [norm_logSeries_coeff_eq_inv]
  simpa only [inv_div_inv, Nat.cast_succ, inv_div, inv_one] using
    (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).inv₀ one_ne_zero

/-- The ratio of consecutive coefficient norms over `ℚ` tends to one. -/
theorem tendsto_norm_logSeries_coeff_ratio :
    Tendsto (fun n : ℕ => ‖((-1 : ℚ) ^ (n + 1) / n)‖ / ‖((-1 : ℚ) ^ (n.succ + 1) / n.succ)‖)
      atTop (𝓝 1) :=
  tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra

/-- The ratio of consecutive coefficient norms over `ℝ` tends to one. -/
theorem tendsto_norm_logSeries_coeff_ratio_real :
    Tendsto (fun n : ℕ => ‖((-1 : ℝ) ^ (n + 1) / n)‖ / ‖((-1 : ℝ) ^ (n.succ + 1) / n.succ)‖)
      atTop (𝓝 1) :=
  tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra

variable [NormedRing 𝔸]

/-- The ratio test gives a unit lower bound even if the norm of the unit differs from one. -/
theorem one_le_logSeries_radius [NormedAlgebra 𝕂 𝔸] : 1 ≤ (logSeries 𝕂 𝔸).radius := by
  rw [logSeries_eq_ofScalars]
  simpa only [inv_one, ENNReal.coe_one] using inv_le_ofScalars_radius_of_tendsto 𝔸
    (fun n : ℕ => (-1 : 𝕂) ^ (n + 1) / n) (r := 1) (by
      simpa only [inv_div, inv_one, NNReal.coe_one] using
        (tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra (𝕂 := 𝕂)).inv₀ one_ne_zero)

/-- For a normalized unit, the radius is exactly one. -/
theorem logSeries_radius_eq_one_of_normedAlgebra [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] :
    (logSeries 𝕂 𝔸).radius = 1 := by
  rw [logSeries_eq_ofScalars]
  exact ofScalars_radius_eq_of_tendsto 𝔸 _ (r := 1) one_ne_zero
    tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra

variable [NormedAlgebra ℚ 𝔸] [NormOneClass 𝔸] in
/-- The radius of `logSeries ℚ 𝔸` is one. -/
theorem logSeries_radius_eq_one : (logSeries ℚ 𝔸).radius = 1 :=
  logSeries_radius_eq_one_of_normedAlgebra

variable [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] in
/-- The radius of `logSeries ℝ 𝔸` is one. -/
theorem logSeries_radius_eq_one_real : (logSeries ℝ 𝔸).radius = 1 :=
  logSeries_radius_eq_one_of_normedAlgebra

end Radius

/-! ### Summability inside the ball

`logSeries` is an `ofScalars` series like `expSeries`, so summability inside the ball is read off
`FormalMultilinearSeries.summable_norm_apply`. Unlike `expSeries`, whose radius is infinite, these
are the only summability statements available here: there is no counterpart of `expSeries_summable`
without the ball hypothesis. -/

section PowerSeries

variable [NontriviallyNormedField 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **The log series is summable in norm inside its ball.** Counterpart of
`NormedSpace.norm_expSeries_summable_of_mem_ball`. -/
theorem norm_logSeries_summable_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    Summable fun n => ‖logSeries 𝕂 𝔸 n fun _ => x‖ :=
  (logSeries 𝕂 𝔸).summable_norm_apply hx

/-- Diagonal form of `norm_logSeries_summable_of_mem_ball`. Counterpart of
`NormedSpace.norm_expSeries_summable_of_mem_ball'`. -/
theorem norm_logSeries_summable_of_mem_ball' (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    Summable fun n : ℕ => ‖((-1 : 𝕂) ^ (n + 1) / n) • x ^ n‖ := by
  change Summable (norm ∘ _)
  rw [← logSeries_apply_eq']
  exact norm_logSeries_summable_of_mem_ball x hx

variable [CompleteSpace 𝔸]

/-- **The log series is summable inside its ball.** Counterpart of
`NormedSpace.expSeries_summable_of_mem_ball`. -/
theorem logSeries_summable_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    Summable fun n => logSeries 𝕂 𝔸 n fun _ => x :=
  (norm_logSeries_summable_of_mem_ball x hx).of_norm

/-- Diagonal form of `logSeries_summable_of_mem_ball`. Counterpart of
`NormedSpace.expSeries_summable_of_mem_ball'`. -/
theorem logSeries_summable_of_mem_ball' (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    Summable fun n : ℕ => ((-1 : 𝕂) ^ (n + 1) / n) • x ^ n :=
  (norm_logSeries_summable_of_mem_ball' x hx).of_norm

/-! ### The power series

`log` is the sum of its power series on the open ball around `1` with the series' actual radius.
For rational and real scalars, that radius is at least one, with equality when `‖1‖ = 1`.
The generic statements below use the actual radius. -/

variable [CharZero 𝕂]

/-- **`log (1 + x)` is the sum of the log series inside its ball of convergence.** Counterpart of
`expSeries_hasSum_exp_of_mem_ball`. The scalar field has characteristic zero; the radius is the
actual radius of the series, without an assumption on the norm of rational scalars. -/
theorem logSeries_hasSum_log_one_add_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    HasSum (fun n => logSeries 𝕂 𝔸 n fun _ => x) (log (1 + x)) := by
  simpa only [log_eq_logSeries_sum 𝕂, add_sub_cancel_left] using
    FormalMultilinearSeries.hasSum (logSeries 𝕂 𝔸) hx

/-- Diagonal form of `logSeries_hasSum_log_one_add_of_mem_ball`. Counterpart of
`expSeries_hasSum_exp_of_mem_ball'`. -/
theorem logSeries_hasSum_log_one_add_of_mem_ball' (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    HasSum (fun n : ℕ => ((-1 : 𝕂) ^ (n + 1) / n) • x ^ n) (log (1 + x)) := by
  rw [← logSeries_apply_eq']
  exact logSeries_hasSum_log_one_add_of_mem_ball x hx

/-- **`log` has its power series on its ball of convergence**, whenever that radius is positive. -/
theorem log_hasFPowerSeriesOnBall_of_radius_pos (h : 0 < (logSeries 𝕂 𝔸).radius) :
    HasFPowerSeriesOnBall log (logSeries 𝕂 𝔸) 1 (logSeries 𝕂 𝔸).radius := by
  simpa only [log_eq_logSeries_sum 𝕂, zero_add] using
    ((logSeries 𝕂 𝔸).hasFPowerSeriesOnBall h).comp_sub (1 : 𝔸)

end PowerSeries

section Ball

variable [NormedRing 𝔸]

private lemma mem_eball_logSeries_radius_of_norm_lt_one [NontriviallyNormedField 𝕂]
    [NormedAlgebra ℚ 𝕂] [NormedAlgebra 𝕂 𝔸] {x : 𝔸} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius := by
  rw [mem_eball_zero_iff, ← ofReal_norm]
  exact (ENNReal.ofReal_lt_one.mpr hx).trans_le one_le_logSeries_radius

variable [NormedAlgebra ℚ 𝔸]

/-- Any point of the open unit ball lies inside the radius of convergence. -/
theorem mem_eball_logSeries_radius {x : 𝔸} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : 𝔸) (logSeries ℚ 𝔸).radius :=
  mem_eball_logSeries_radius_of_norm_lt_one hx

variable [CompleteSpace 𝔸]

/-- The logarithm agrees with its series throughout its ball of convergence. -/
theorem log_hasFPowerSeriesOnBall_radius :
    HasFPowerSeriesOnBall log (logSeries ℚ 𝔸) 1 (logSeries ℚ 𝔸).radius :=
  log_hasFPowerSeriesOnBall_of_radius_pos (zero_lt_one.trans_le one_le_logSeries_radius)

/-- The logarithm agrees with its series on the open unit ball around `1`. -/
theorem log_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall log (logSeries ℚ 𝔸) 1 1 :=
  log_hasFPowerSeriesOnBall_radius.mono zero_lt_one one_le_logSeries_radius

/-- **`log` has a power series at its center.** Counterpart of
`hasFPowerSeriesAt_exp_zero_of_radius_pos`. -/
theorem log_hasFPowerSeriesAt_one : HasFPowerSeriesAt log (logSeries ℚ 𝔸) 1 :=
  log_hasFPowerSeriesOnBall.hasFPowerSeriesAt

/-- **`log` is continuous on its ball.** Counterpart of `continuousOn_exp`, whose ball is instead
all of `𝔸`. -/
theorem continuousOn_log :
    ContinuousOn (log : 𝔸 → 𝔸) (Metric.eball (1 : 𝔸) (logSeries ℚ 𝔸).radius) :=
  log_hasFPowerSeriesOnBall_radius.continuousOn

/-- The logarithm is analytic at every point of its ball of convergence. -/
theorem analyticAt_log_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (1 : 𝔸) (logSeries ℚ 𝔸).radius) :
    AnalyticAt ℚ log x :=
  log_hasFPowerSeriesOnBall_radius.analyticAt_of_mem hx

end Ball

/-! ### The `ℝ`-power series of `log (1 + ·)`

These results express the same logarithm with real coefficients, as used in the term-by-term
differentiation below. -/

section BallReal

variable [NormedRing 𝔸]

variable [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- **`log (1 + x)` is the sum of the `ℝ`-series inside its ball of convergence.** Counterpart of
`logSeries_hasSum_log_one_add_of_mem_ball`, specialized to real scalars. -/
theorem logSeries_hasSum_log_one_add_of_mem_ball_real (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries ℝ 𝔸).radius) :
    HasSum (fun n => logSeries ℝ 𝔸 n fun _ => x) (log (1 + x)) :=
  logSeries_hasSum_log_one_add_of_mem_ball x hx

variable [NormedAlgebra ℝ 𝔸] in
/-- Any point of the open unit ball lies inside the radius of convergence, over `ℝ`. -/
theorem mem_eball_logSeries_radius_real {x : 𝔸} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : 𝔸) (logSeries ℝ 𝔸).radius :=
  mem_eball_logSeries_radius_of_norm_lt_one hx

variable [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- The real series for `x ↦ log (1 + x)` converges on the open unit ball. -/
theorem hasFPowerSeriesOnBall_log_one_add_real :
    HasFPowerSeriesOnBall (fun y : 𝔸 => log (1 + y)) (logSeries ℝ 𝔸) 0 1 := by
  have hr := one_le_logSeries_radius (𝕂 := ℝ) (𝔸 := 𝔸)
  have h := (log_hasFPowerSeriesOnBall_of_radius_pos
    (zero_lt_one.trans_le hr)).mono zero_lt_one hr
  simpa only [sub_neg_eq_add, add_neg_cancel, add_comm] using h.comp_sub (-1 : 𝔸)

end BallReal

/-! ### Remainder bounds for `log (1 + ·)`

The logarithm is `x ↦ log (1 + x) = ∑ₙ cₙ • xⁿ` with `cₙ = (-1)^(n+1)/n`, so its remainder after
the partial sum through `x^(n-1)` is the tail of that series and is bounded by the corresponding
geometric tail. The statements here are parametrized by `n`: the nine arity-indexed lemmas of
`Lean-BCH/BCH/LogSeries.lean` (`norm_logOnePlus_le` and the `norm_logOnePlus_sub_…_le` chain
through order nine) are the cases `n = 1, 2, 3, …, 9` of `norm_log_one_add_sub_logPartialSum_le`.
The full logarithm bound is also proved without completeness, directly from the defining sum.

Following `exp`'s treatment in `Mathlib/Analysis/Normed/Algebra/Exponential.lean`, the *truncated*
form `1 + x` is the one used: there is deliberately no separate `logOnePlus` name. -/
section PartialSumNorm

variable [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- The norm of a rational logarithm coefficient is the reciprocal of its index. -/
@[simp]
theorem norm_logCoeff (i : ℕ) : ‖logCoeff i‖ = (i : ℝ)⁻¹ :=
  norm_logSeries_coeff i

/-- **The log coefficients have norm at most `1`.** -/
theorem norm_logCoeff_le_one (i : ℕ) : ‖logCoeff i‖ ≤ 1 := by
  rw [norm_logCoeff]
  exact Nat.cast_inv_le_one i

/-- **Each logarithm term is bounded by the corresponding power of the norm.** The constant
coefficient vanishes, so this estimate does not require `‖1‖ = 1`. -/
theorem norm_logCoeff_smul_pow_le (x : 𝔸) (i : ℕ) :
    ‖logCoeff i • x ^ i‖ ≤ ‖x‖ ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · calc ‖logCoeff i • x ^ i‖ = ‖logCoeff i‖ * ‖x ^ i‖ := norm_smul _ _
      _ ≤ 1 * ‖x‖ ^ i :=
        mul_le_mul (norm_logCoeff_le_one i) (norm_pow_le' x hi) (norm_nonneg _) zero_le_one
      _ = ‖x‖ ^ i := one_mul _

/-- **A tail of the log series is bounded by the geometric tail of `x`.** The `k`-th term is
`logCoeff (k + n) • x^(k + n)`, and `‖logCoeff i‖ ≤ 1`. -/
private lemma norm_logSeries_tail_le (x : 𝔸) {n : ℕ} (hx : ‖x‖ < 1) :
    ‖∑' k : ℕ, logCoeff (k + n) • x ^ (k + n)‖ ≤ ‖x‖ ^ n * (1 - ‖x‖)⁻¹ := by
  have hterm : ∀ k : ℕ, ‖logCoeff (k + n) • x ^ (k + n)‖ ≤ ‖x‖ ^ n * ‖x‖ ^ k := by
    intro k
    simpa only [pow_add, mul_comm] using norm_logCoeff_smul_pow_le x (k + n)
  exact tsum_of_norm_bounded
    (f := fun k : ℕ => logCoeff (k + n) • x ^ (k + n))
    ((hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_left (‖x‖ ^ n)) hterm

/-- Dropping a zero constant term preserves the sum even without summability. -/
private lemma tsum_eq_tsum_succ_of_zero {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} (h : f 0 = 0) : ∑' n, f n = ∑' n, f (n + 1) :=
  (tsum_pnat_eq_tsum_of_eq_zero h).symm.trans tsum_pnat_eq_tsum_succ

/-- The norm of `log (1 + x)` is bounded by `‖x‖ / (1 - ‖x‖)` without completeness. -/
theorem norm_log_one_add_le (x : 𝔸) (hx : ‖x‖ < 1) :
    ‖log (1 + x)‖ ≤ ‖x‖ / (1 - ‖x‖) := by
  rw [congrFun (log_eq_tsum ℚ) (1 + x), add_sub_cancel_left, tsum_eq_tsum_succ_of_zero (by simp)]
  simpa only [logCoeff, pow_one, ← div_eq_mul_inv] using norm_logSeries_tail_le x (n := 1) hx

variable [CompleteSpace 𝔸]

/-- `log (1 + x)` is the partial sum through degree `n - 1` plus the tail of the log series. -/
theorem log_one_add_eq_logPartialSum_add_tsum (x : 𝔸) (n : ℕ) (hx : ‖x‖ < 1) :
    log (1 + x) = logPartialSum 𝔸 n x
      + ∑' k : ℕ, logCoeff (k + n) • x ^ (k + n) := by
  have h := logSeries_hasSum_log_one_add_of_mem_ball' x (mem_eball_logSeries_radius hx)
  exact ((h.summable.sum_add_tsum_nat_add n).trans h.tsum_eq).symm

/-- **The `n`-th remainder of `log (1 + ·)` is bounded by `‖x‖ ^ n · (1 - ‖x‖)⁻¹`.**
Each term satisfies `‖logCoeff i • x ^ i‖ ≤ ‖x‖ ^ i`, including the vanishing constant term.
Summing these bounds gives the geometric tail. At `n = 1`, the vanishing constant coefficient
gives the strong bound on the norm of `log (1 + x)` itself.

This is the parametrized form of the nine arity-indexed lemmas of
`Lean-BCH/BCH/LogSeries.lean` (`norm_logOnePlus_le` and the `norm_logOnePlus_sub_…_le` chain
through order nine). Only `‖cᵢ‖ = 1/i ≤ 1` enters, so no arithmetic identity of the coefficients
is used, and the dominating series is the geometric one. -/
theorem norm_log_one_add_sub_logPartialSum_le (x : 𝔸) (n : ℕ) (hx : ‖x‖ < 1) :
    ‖log (1 + x) - logPartialSum 𝔸 n x‖ ≤ ‖x‖ ^ n * (1 - ‖x‖)⁻¹ := by
  rw [log_one_add_eq_logPartialSum_add_tsum x n hx, add_sub_cancel_left]
  exact norm_logSeries_tail_le x hx

/-- A bound on the argument gives a common scalar majorant for every logarithmic remainder. -/
theorem norm_log_one_add_sub_logPartialSum_le_of_norm_le (x : 𝔸) (n : ℕ) {r : ℝ}
    (hx : ‖x‖ ≤ r) (hr : r < 1) :
    ‖log (1 + x) - logPartialSum 𝔸 n x‖ ≤ r ^ n * (1 - r)⁻¹ := by
  refine (norm_log_one_add_sub_logPartialSum_le x n (hx.trans_lt hr)).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx n)
    (inv_anti₀ (sub_pos.mpr hr) (sub_le_sub_left hx 1))
    (inv_nonneg.mpr (sub_nonneg.mpr (hx.trans hr.le)))
    (pow_nonneg ((norm_nonneg x).trans hx) n)

/-- A quarter-radius argument budget bounds every logarithmic tail uniformly. -/
lemma norm_log_one_add_sub_logPartialSum_le_two_mul (y : 𝔸) (n : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hs4 : s < 1 / 4) (hy : ‖y‖ ≤ 2 * s) :
    ‖log (1 + y) - logPartialSum 𝔸 n y‖ ≤ 2 ^ (n + 1) * s ^ n := by
  have hden : 1 / 2 ≤ 1 - 2 * s := by linarith only [hs4]
  calc
    _ ≤ (2 * s) ^ n * (1 - 2 * s)⁻¹ :=
      norm_log_one_add_sub_logPartialSum_le_of_norm_le y n hy (by linarith only [hs4])
    _ ≤ (2 * s) ^ n * (2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden
    _ = _ := by rw [mul_pow, pow_succ, mul_right_comm]

/-- `‖log (1 + x) - x‖ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹` for `‖x‖ < 1`. -/
theorem norm_log_one_add_sub_le (x : 𝔸) (hx : ‖x‖ < 1) :
    ‖log (1 + x) - x‖ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ := by
  simpa only [logPartialSum_two] using norm_log_one_add_sub_logPartialSum_le x 2 hx

/-- `‖log (1 + x) - x + x²/2‖ ≤ ‖x‖ ^ 3 * (1 - ‖x‖)⁻¹` for `‖x‖ < 1`. -/
theorem norm_log_one_add_sub_add_sq_le (x : 𝔸) (hx : ‖x‖ < 1) :
    ‖log (1 + x) - x + (2 : ℚ)⁻¹ • x ^ 2‖ ≤ ‖x‖ ^ 3 * (1 - ‖x‖)⁻¹ := by
  simpa only [logPartialSum_three, sub_eq_add_neg, neg_add, neg_neg, add_assoc] using
    norm_log_one_add_sub_logPartialSum_le x 3 hx

/-- `‖log (1 + x) - x + x²/2 - x³/3‖ ≤ ‖x‖ ^ 4 * (1 - ‖x‖)⁻¹` for `‖x‖ < 1`. -/
theorem norm_log_one_add_sub_add_sq_sub_cube_le (x : 𝔸) (hx : ‖x‖ < 1) :
    ‖log (1 + x) - x + (2 : ℚ)⁻¹ • x ^ 2 - (3 : ℚ)⁻¹ • x ^ 3‖
      ≤ ‖x‖ ^ 4 * (1 - ‖x‖)⁻¹ := by
  simpa only [logPartialSum_four, sub_eq_add_neg, neg_add, neg_neg, add_assoc] using
    norm_log_one_add_sub_logPartialSum_le x 4 hx

/-- The logarithm Taylor error is bounded by a geometric tail. -/
lemma norm_log_one_add_sub_quartic_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (y : 𝔸) (hy : ‖y‖ < 1) :
    ‖log (1 + y) - y + (2 : ℚ)⁻¹ • y ^ 2 - (3 : ℚ)⁻¹ • y ^ 3 + (4 : ℚ)⁻¹ • y ^ 4‖ ≤ ‖y‖ ^ 5 / (1 -
      ‖y‖) := by
  have h := FQFP.norm_log_one_add_sub_logPartialSum_le y 5 hy
  norm_num [logPartialSum, logCoeff, Finset.sum_range_succ] at h
  simpa [sub_eq_add_neg, div_eq_mul_inv, add_comm, add_left_comm, add_assoc] using h

end PartialSumNorm

/-! ### The derivative at the center

The derivative at the center of a power series is its linear coefficient. For the log series,
that coefficient is the identity. -/

section Deriv

variable [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- **The linear coefficient of the log series is the identity.** -/
@[simp]
theorem continuousMultilinearCurryFin1_logSeries_apply_one :
    continuousMultilinearCurryFin1 ℚ 𝔸 𝔸 (logSeries ℚ 𝔸 1) = 1 := by
  ext y
  rw [one_apply_eq_self, continuousMultilinearCurryFin1_apply, Fin.snoc_zero]
  exact logSeries_apply_one y

/-- **The first coefficient of the log series, as a multilinear map.** Restates
`continuousMultilinearCurryFin1_logSeries_apply_one` in the uncurried form used when composing with
another series. -/
theorem logSeries_apply_one_const (v : 𝔸) :
    (logSeries ℚ 𝔸) 1 (fun _ : Fin 1 => v) = v :=
  logSeries_apply_one v

/-! #### The differential at `1`

Completeness allows us to identify the differential with the linear coefficient. -/

variable [CompleteSpace 𝔸]

/-- **`log` is strictly differentiable at `1`, with derivative the identity.** Counterpart of
`hasStrictFDerivAt_exp_zero_of_radius_pos`. -/
theorem hasStrictFDerivAt_log_one :
    HasStrictFDerivAt (log : 𝔸 → 𝔸) (1 : 𝔸 →L[ℚ] 𝔸) 1 := by
  have hf : HasFPowerSeriesAt (log : 𝔸 → 𝔸) (logSeries ℚ 𝔸) 1 := log_hasFPowerSeriesAt_one
  simpa only [hf.fderiv_eq, continuousMultilinearCurryFin1_logSeries_apply_one] using
    hf.analyticAt.hasStrictFDerivAt

/-- **`log` has derivative the identity at `1`.** Counterpart of
`hasFDerivAt_exp_zero_of_radius_pos`. -/
theorem hasFDerivAt_log_one :
    HasFDerivAt (log : 𝔸 → 𝔸) (1 : 𝔸 →L[ℚ] 𝔸) 1 :=
  hasStrictFDerivAt_log_one.hasFDerivAt

end Deriv

/-! ### The exponential of the logarithm

We prove `exp (log (1 + x)) = 1 + x` for `‖x‖ < 1` by showing that
`t ↦ exp (-log (1 + t • x)) * (1 + t • x)` is constant on `[0, 1]`.

Term-by-term differentiation gives
`Dₓ(t) = ∑' n, (-t) ^ n • x ^ (n + 1)`
as the derivative of `t ↦ log (1 + t • x)`. The geometric-series identity gives
`Dₓ(t) * (1 + t • x) = x`, so the derivative of the product vanishes. Its value at `t = 0` is `1`.

Values of `t ↦ log (1 + t • x)` commute. This allows the derivative of the exponential along the
curve to be obtained from its derivative at `0` using
`exp (f s) = exp (f t) * exp (f s - f t)`.

The real scalar structure used by the curve is constructed internally from completeness and the
normed rational algebra structure. -/

section ExpLog

variable [NormedRing 𝔸]

/-- The dominating series for the term-wise derivatives is summable when `r ‖x‖ < 1`. -/
private lemma summable_logTerm_deriv_bound (x : 𝔸) {r : ℝ} (hr : 0 < r) (hrx : r * ‖x‖ < 1) :
    Summable fun n : ℕ => r ^ n * ‖x‖ ^ (n + 1) := by
  simpa only [mul_pow, pow_succ, mul_assoc] using
    (summable_geometric_of_lt_one (mul_nonneg hr.le (norm_nonneg x)) hrx).mul_right ‖x‖

section

variable [NormedAlgebra ℝ 𝔸]

/-- The constant term vanishes, so we can start at degree one without assuming summability. -/
private lemma log_one_add_smul_eq_tsum (x : 𝔸) (s : ℝ) :
    log (1 + s • x) = ∑' n : ℕ, ((-1 : ℝ) ^ n / (n + 1) * s ^ (n + 1)) • x ^ (n + 1) := by
  rw [congrFun (log_eq_tsum ℝ) (1 + s • x), add_sub_cancel_left,
    tsum_eq_tsum_succ_of_zero (by simp)]
  refine tsum_congr fun n => ?_
  rw [pow_add (-1 : ℝ) n 2, neg_one_pow_two, mul_one, Nat.cast_add, Nat.cast_one,
    smul_pow, smul_smul]

/-- Term-by-term derivative of the log series along `s ↦ s • x`. -/
private lemma hasDerivAt_logTerm_smul (x : 𝔸) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((-1 : ℝ) ^ n / (n + 1) * s ^ (n + 1)) • x ^ (n + 1))
      ((-t) ^ n • x ^ (n + 1)) t := by
  refine (((hasDerivAt_pow (n + 1) t).const_mul ((-1 : ℝ) ^ n / (n + 1))).smul_const
    (x ^ (n + 1))).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), neg_pow t]

/-- **Two points of the curve `s ↦ log (1 + s • x)` commute**: both are limits of polynomials in
`x`. -/
private lemma commute_log_one_add_smul (x : 𝔸) (t s : ℝ) :
    Commute (log (1 + t • x)) (log (1 + s • x)) :=
  (((Commute.one_left (1 + s • x)).add_left
    ((Commute.one_right (t • x)).add_right
      (((Commute.refl x).smul_left t).smul_right s)))).log

/-- Uniform bound for the term-wise derivative on `Ioo (-r) r`. -/
private lemma norm_hasDerivAt_logTerm_le (x : 𝔸) (n : ℕ) {r : ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo (-r) r) :
    ‖(-t) ^ n • x ^ (n + 1)‖ ≤ r ^ n * ‖x‖ ^ (n + 1) := by
  have htabs := abs_lt.mpr ht
  rw [norm_smul, norm_pow, norm_neg, Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) htabs.le n)
    (norm_pow_le' x (Nat.succ_pos n)) (norm_nonneg _) (pow_nonneg ((abs_nonneg t).trans htabs.le) n)

end

variable [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- Factoring out `x` on the left leaves a geometric series in `-(t • x)`. -/
private lemma log_one_add_smul_deriv_mul (x : 𝔸) (t : ℝ) (ht : |t| * ‖x‖ < 1) :
    (∑' n : ℕ, (-t) ^ n • x ^ (n + 1)) * (1 + t • x) = x := by
  have htx : ‖-(t • x)‖ < 1 := by rwa [norm_neg, norm_smul, Real.norm_eq_abs]
  have hseries : (∑' n : ℕ, (-t) ^ n • x ^ (n + 1)) =
      x * ∑' n : ℕ, (-(t • x)) ^ n := by
    rw [← (summable_geometric_of_norm_lt_one htx).tsum_mul_left]
    exact tsum_congr fun n => by rw [← neg_smul, smul_pow, mul_smul_comm, pow_succ']
  rw [hseries, mul_assoc, ← sub_neg_eq_add, geom_series_mul_neg _ htx, mul_one]

/-- Differentiate the log series on an open interval where its derivatives are uniformly
bounded by a summable geometric series. -/
private lemma hasDerivAt_log_one_add_smul_tsum (x : 𝔸) (t : ℝ) (ht : |t| * ‖x‖ < 1) :
    HasDerivAt (fun s : ℝ => log (1 + s • x))
      (∑' n : ℕ, (-t) ^ n • x ^ (n + 1)) t := by
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_mul_lt (sub_pos.mpr ht) ‖x‖
  obtain ⟨r, htr, hrx⟩ : ∃ r : ℝ, |t| < r ∧ r * ‖x‖ < 1 :=
    ⟨|t| + δ, lt_add_of_pos_right _ hδ, by linarith only [hδx]⟩
  have hr := (abs_nonneg t).trans_lt htr
  simp_rw [log_one_add_smul_eq_tsum]
  refine hasDerivAt_tsum_of_isPreconnected (summable_logTerm_deriv_bound x hr hrx)
    isOpen_Ioo isPreconnected_Ioo (fun n s _ => hasDerivAt_logTerm_smul x n s)
    (fun n s hs => norm_hasDerivAt_logTerm_le x n hs) ⟨neg_lt_zero.mpr hr, hr⟩ ?_ (abs_lt.mp htr)
  simp

/-- The chain rule for `exp` along a curve whose values commute with `f t`.

Writing `exp (f s) = exp (f t) * exp (f s - f t)` reduces the derivative of `exp ∘ f` to the
Fréchet derivative of `exp` at `0`, which is the identity map. -/
private lemma hasDerivAt_exp_of_hasDerivAt_commute {f : ℝ → 𝔸} {f' : 𝔸} {t : ℝ}
    (hf : HasDerivAt f f' t) (hcomm : ∀ s : ℝ, Commute (f t) (f s)) :
    HasDerivAt (fun s => exp (f s)) (exp (f t) * f') t := by
  have h : HasDerivAt (fun s => exp (f s - f t)) f' t := by
    simpa only [Function.comp_def, one_apply_eq_self] using
      (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).comp_hasDerivAt_of_eq t
        (hf.sub_const (f t)) (sub_self (f t)).symm
  refine (h.const_mul (exp (f t))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simpa only [add_sub_cancel] using exp_add_of_commute ((hcomm s).sub_right (Commute.refl (f t)))

end ExpLog

section ExpLogMain

variable [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- **`exp (log (1 + x)) = 1 + x` for `‖x‖ < 1`.**

The function `Q t = exp (-(log (1 + t • x))) * (1 + t • x)` has `Q 0 = 1` and `Q' = 0`.
The geometric series for the derivative of `log (1 + t • x)` gives the cancellation
without requiring `‖1‖ = 1`. -/
theorem exp_log_one_add (x : 𝔸) (hx : ‖x‖ < 1) : exp (log (1 + x)) = 1 + x := by
  suffices h : exp (-(log (1 + x))) * (1 + x) = 1 by
    apply (isUnit_exp (-log (1 + x))).mul_left_cancel
    rw [TrotterError.exp_neg_mul_self, h]
  let Q : ℝ → 𝔸 := fun t => exp (-(log (1 + t • x))) * (1 + t • x)
  suffices Q 1 = Q 0 by simpa [Q] using this
  have hQderivOn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt Q 0 t := by
    have htx : |t| * ‖x‖ < 1 := by
      rw [abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
    let L : ℝ → 𝔸 := fun s => log (1 + s • x)
    have hL' := hasDerivAt_log_one_add_smul_tsum x t htx
    have hexp' := hasDerivAt_exp_of_hasDerivAt_commute hL'.neg fun s =>
      (commute_log_one_add_smul x t s).neg_left.neg_right
    have hlin : HasDerivAt (fun s : ℝ => 1 + s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x |>.const_add 1
    refine (hexp'.mul hlin).congr_deriv ?_
    change exp (-L t) * (-(∑' n : ℕ, (-t) ^ n • x ^ (n + 1))) * (1 + t • x) +
      exp (-L t) * x = 0
    rw [mul_assoc, neg_mul, ← mul_add, log_one_add_smul_deriv_mul x t htx,
      neg_add_cancel, mul_zero]
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hQderivOn t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hQderivOn t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
    1 (Set.right_mem_Icc.mpr zero_le_one)

/-- **`exp (log y) = y` for `‖y - 1‖ < 1`.** The form of `exp_log_one_add` at center `1`. -/
theorem exp_log {y : 𝔸} (hy : ‖y - 1‖ < 1) : exp (log y) = y := by
  simpa only [add_sub_cancel] using exp_log_one_add (y - 1) hy

/-! ### The quadratic remainder of `exp`

`exp_eq_one_of_norm_lt` below needs the second-order remainder `‖exp z - 1 - z‖`, which is
`norm_exp_sub_one_sub_id_le`. -/

/-- If `exp z = 1`, the quadratic remainder gives `‖z‖ ≤ ‖z‖ ^ 2` on the ball of radius
`log 2`. Since this radius is less than one, `z` must vanish. -/
theorem exp_eq_one_of_norm_lt (z : 𝔸) (hz : exp z = 1) (hn : ‖z‖ < Real.log 2) : z = 0 := by
  have hsmall : ‖z‖ < 1 := hn.trans_le (by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hbound := (norm_exp_sub_one_sub_id_le z).trans
    (real_exp_sub_one_sub_id_le_sq (norm_nonneg z) hsmall.le)
  rw [hz, sub_self, zero_sub, norm_neg] at hbound
  by_contra hne
  have hlt : ‖z‖ ^ 2 < ‖z‖ := by
    rw [sq]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hne) hsmall
  exact hlt.not_ge hbound

/-! ### Continuity of `log (1 + ·)` on a closed ball

Under `y ↦ 1 + y`, the closed ball of radius `r < 1` maps into the open unit ball around
`1`, where `log_hasFPowerSeriesOnBall` gives continuity. -/

/-- `log (1 + ·)` is continuous on `closedBall 0 r` for `r < 1`. -/
theorem continuousOn_log_one_add {r : ℝ} (hr : r < 1) :
    ContinuousOn (fun y : 𝔸 => log (1 + y)) (Metric.closedBall (0 : 𝔸) r) := by
  refine log_hasFPowerSeriesOnBall.continuousOn.comp
    (continuousOn_const.add continuousOn_id) fun y hy => ?_
  rw [Metric.mem_eball, edist_dist, dist_eq_norm, add_sub_cancel_left, ENNReal.ofReal_lt_one]
  exact (mem_closedBall_zero_iff.mp hy).trans_lt hr

/-! ### The `log ∘ exp` identity

On the open ball of radius `log 2`, the continuous function `x ↦ log (exp x) - x` takes
values in the kernel of the exponential. Its norm starts at zero and cannot take any value
strictly between zero and `log 2`. The intermediate value theorem forces it to vanish. -/

/-- The logarithm inverts the exponential on the ball where the BCH series converges. -/
theorem log_exp_of_norm_lt (a : 𝔸) (ha : ‖a‖ < Real.log 2) : log (exp a) = a := by
  let B := Metric.ball (0 : 𝔸) (Real.log 2)
  let f : 𝔸 → 𝔸 := fun x => log (exp x) - x
  have hball (x : 𝔸) (hx : x ∈ B) : ‖exp x - 1‖ < 1 :=
    norm_exp_sub_one_lt_one x (mem_ball_zero_iff.mp hx)
  have hcont : ContinuousOn f B := by
    refine (log_hasFPowerSeriesOnBall.continuousOn.comp
      exp_continuous.continuousOn ?_).sub continuousOn_id
    intro x hx
    rw [Metric.mem_eball, edist_dist, dist_eq_norm, ENNReal.ofReal_lt_one]
    exact hball x hx
  have hker (x : 𝔸) (hx : x ∈ B) : exp (f x) = 1 := by
    have hc : Commute (log (exp x)) x := (Commute.refl x).exp_left.log_left
    rw [show f x = log (exp x) + -x from sub_eq_add_neg _ _, exp_add_of_commute hc.neg_right,
      exp_log (hball x hx), TrotterError.exp_mul_neg_self]
  suffices f a = 0 from sub_eq_zero.mp this
  apply exp_eq_one_of_norm_lt _ (hker a (mem_ball_zero_iff.mpr ha))
  refine lt_of_not_ge fun hlarge => ?_
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨r, hr, hr'⟩ := exists_between hpos
  have hmid : r ∈ Set.Icc ‖f 0‖ ‖f a‖ := by
    refine ⟨?_, hr'.le.trans hlarge⟩
    simpa [f] using hr.le
  obtain ⟨x, hx, heq⟩ := (convex_ball (0 : 𝔸) (Real.log 2)).isPreconnected.intermediate_value
    (Metric.mem_ball_self hpos) (mem_ball_zero_iff.mpr ha) hcont.norm hmid
  have hx0 := exp_eq_one_of_norm_lt (f x) (hker x hx) (heq.trans_lt hr')
  exact (norm_pos_iff.mp (hr.trans_eq heq.symm)) hx0

end ExpLogMain

end FQFP
