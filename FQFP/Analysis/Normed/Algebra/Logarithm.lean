/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.Coefficients
public import FQFP.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import FQFP.Analysis.Normed.Algebra.RealScalar
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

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

* `NormedSpace.one_le_logSeries_radius` gives a radius of at least one.
  `logSeries_radius_eq_one_of_normedAlgebra` proves equality for a normalized unit over
  a scalar field whose norm extends that of `ℚ`.
* `hasStrictFDerivAt_log_one` gives the identity as the strict derivative at `1`.
* TauCeti supplies the local inverse identities `NormedSpace.log_exp_of_norm_lt_log_two`
  and `NormedSpace.exp_log_of_norm_sub_one_lt_one`.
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

-- Keep the quadratic power form before the general rule expands the list product.
/-- **The quadratic term is `-(1/2) • x^2`.** -/
@[simp high]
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

The norm on a normed `ℚ`-algebra agrees with the rational norm on the coefficients.
The ratio test then determines the exact radius when the unit has norm one. -/

section Radius

variable [NontriviallyNormedField 𝕂] [NormedAlgebra ℚ 𝕂]

variable (𝕂) in
private lemma norm_logSeries_coeff_eq_inv (n : ℕ) :
    ‖((-1 : 𝕂) ^ (n + 1) / n)‖ = (n : ℝ)⁻¹ := by
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
    ← map_natCast (algebraMap ℚ 𝕂) n, norm_algebraMap', ← Rat.norm_cast_real,
    Rat.cast_natCast, Real.norm_natCast]

private lemma tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra :
    Tendsto (fun n : ℕ => ‖((-1 : 𝕂) ^ (n + 1) / n)‖ / ‖((-1 : 𝕂) ^ (n.succ + 1) / n.succ)‖)
      atTop (𝓝 1) := by
  simp_rw [norm_logSeries_coeff_eq_inv]
  simpa only [inv_div_inv, Nat.cast_succ, inv_div, inv_one] using
    (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).inv₀ one_ne_zero

variable [NormedRing 𝔸]

/-- For a normalized unit, the radius is exactly one. -/
theorem logSeries_radius_eq_one_of_normedAlgebra [NormedAlgebra 𝕂 𝔸] [NormOneClass 𝔸] :
    (logSeries 𝕂 𝔸).radius = 1 := by
  rw [logSeries_eq_ofScalars]
  exact ofScalars_radius_eq_of_tendsto 𝔸 _ (r := 1) one_ne_zero
    tendsto_norm_logSeries_coeff_ratio_of_normedAlgebra

end Radius

/-! ### Power series on the full ball of convergence

TauCeti gives the unit ball uniformly. Here we retain the actual radius of the series. -/

section PowerSeries

variable [NontriviallyNormedField 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
  [CharZero 𝕂]

/-- **`log (1 + x)` is the sum of the log series inside its ball of convergence.** Counterpart of
`expSeries_hasSum_exp_of_mem_ball`. The scalar field has characteristic zero; the radius is the
actual radius of the series, without an assumption on the norm of rational scalars. -/
theorem logSeries_hasSum_log_one_add_of_mem_ball (x : 𝔸)
    (hx : x ∈ Metric.eball (0 : 𝔸) (logSeries 𝕂 𝔸).radius) :
    HasSum (fun n => logSeries 𝕂 𝔸 n fun _ => x) (log (1 + x)) := by
  simpa only [log_eq_logSeries_sum 𝕂, add_sub_cancel_left] using
    FormalMultilinearSeries.hasSum (logSeries 𝕂 𝔸) hx

/-- The logarithm agrees with its series throughout the ball of convergence. -/
theorem log_hasFPowerSeriesOnBall_radius :
    HasFPowerSeriesOnBall log (logSeries 𝕂 𝔸) 1 (logSeries 𝕂 𝔸).radius := by
  have h := zero_lt_one.trans_le (one_le_logSeries_radius 𝕂 𝔸)
  simpa only [log_eq_logSeries_sum 𝕂, zero_add] using
    ((logSeries 𝕂 𝔸).hasFPowerSeriesOnBall h).comp_sub (1 : 𝔸)

end PowerSeries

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
  norm_logSeries_coeff_eq_inv ℚ i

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
  have h := hasSum_log_of_norm_sub_one_lt_one ℚ (y := 1 + x) (by simpa using hx)
  simp only [add_sub_cancel_left] at h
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
  simp

/-! #### The differential at `1`

Completeness allows us to identify the differential with the linear coefficient. -/

variable [CompleteSpace 𝔸]

/-- **`log` is strictly differentiable at `1`, with derivative the identity.** Counterpart of
`hasStrictFDerivAt_exp_zero_of_radius_pos`. -/
theorem hasStrictFDerivAt_log_one :
    HasStrictFDerivAt (log : 𝔸 → 𝔸) (1 : 𝔸 →L[ℚ] 𝔸) 1 := by
  have hf := (log_hasFPowerSeriesOnBall ℚ 𝔸).hasFPowerSeriesAt
  simpa only [hf.fderiv_eq, continuousMultilinearCurryFin1_logSeries_apply_one] using
    hf.analyticAt.hasStrictFDerivAt

/-- **`log` has derivative the identity at `1`.** Counterpart of
`hasFDerivAt_exp_zero_of_radius_pos`. -/
theorem hasFDerivAt_log_one :
    HasFDerivAt (log : 𝔸 → 𝔸) (1 : 𝔸 →L[ℚ] 𝔸) 1 :=
  hasStrictFDerivAt_log_one.hasFDerivAt

end Deriv

/-! ### Continuity of `log (1 + ·)` on a closed ball

Under `y ↦ 1 + y`, the closed ball of radius `r < 1` maps into the open unit ball around
`1`, where `NormedSpace.log_hasFPowerSeriesOnBall` gives continuity. -/

variable [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- `log (1 + ·)` is continuous on `closedBall 0 r` for `r < 1`. -/
theorem continuousOn_log_one_add {r : ℝ} (hr : r < 1) :
    ContinuousOn (fun y : 𝔸 => log (1 + y)) (Metric.closedBall (0 : 𝔸) r) := by
  refine (log_hasFPowerSeriesOnBall ℚ 𝔸).continuousOn.comp
    (continuousOn_const.add continuousOn_id) fun y hy => ?_
  rw [Metric.mem_eball, edist_dist, dist_eq_norm, add_sub_cancel_left, ENNReal.ofReal_lt_one]
  exact (mem_closedBall_zero_iff.mp hy).trans_lt hr

end FQFP
