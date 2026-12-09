/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.RealScalar
public import FQFP.Analysis.SpecialFunctions.Integrals.IteratedBounds
public import FQFP.Analysis.ODE.Algebra
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Time-ordered exponential

The time-ordered exponential `exp_T(∫ H dτ)` of arXiv:1912.08854 §2.2, defined via the Dyson
(Neumann/Picard) series `∑' n, D_n` with `D₀ = 1` and `D_{n+1}(t) = ∫ τ in t₁..t, H τ * D_n τ`.
The interval integral carries the orientation, so the definition is automatically two-sided.

## Main results

* `timeOrderedExp_initial`: `exp_T H t₁ t₁ = 1`.
* `timeOrderedExp_hasDerivAt`, `timeOrderedExp_hasDerivAt_lower`: the two differentiation rules
  `∂/∂t₂ exp_T = H·exp_T` and `∂/∂t₁ exp_T = -exp_T·H` (`prelim.tex:44-49`).
* `timeOrderedExp_mul`: the multiplicative property
  `exp_T H t₁ t₃ = exp_T H t₂ t₃ · exp_T H t₁ t₂` (`prelim.tex:52`).
* `timeOrderedExp_mul_inv_self`, `isUnit_timeOrderedExp`, `inverse_timeOrderedExp`:
  every `exp_T H t₁ t₂` is a unit with inverse `exp_T H t₂ t₁`.
* `timeOrderedExp_eq_integral`: the integral equation `U = 1 + ∫ H·U` (`eq:int_eq`).
* `timeOrderedExp_duhamel`: the variation-of-parameters formula (`lem:td_Duhamel`).
* `timeOrderedExp_interaction_picture`: time-ordered evolution in the interaction picture
  (`lem:interaction_picture`).
* `fundamentalTheorem_timeOrderedExp`, `fundamentalTheorem_timeOrderedExp_unique`: the
  fundamental theorem of time-ordered evolution and the uniqueness of its generator (`lem:fte`).
* `timeOrderedExp_const`: `exp_T (fun _ => H) t₁ t₂ = exp ((t₂ - t₁) • H)` (`prelim.tex:41`).
* `timeOrderedExp_norm_le`, `timeOrderedExp_norm_eq_one_of_skewAdjoint`:
  `‖exp_T H t₁ t₂‖ ≤ Real.exp |∫ τ in t₁..t₂, ‖H τ‖|`, and `= 1` when `H` is skew-adjoint
  (`lem:time_ordered_norm_bound`).
* `timeOrderedExp_mem_unitary_of_skewAdjoint`: skew-adjoint generators give unitary evolution.
* `timeOrderedExp_dist_le`, `timeOrderedExp_dist_le_of_skewAdjoint`: distance bounds between
  two evolutions (`cor:time_ordered_distance_bound`).
* `continuous_timeOrderedExp`, `continuous_timeOrderedExp_lower`, `contDiff_timeOrderedExp`:
  continuity/smoothness of the solution in its upper and lower limits.
* `timeOrderedExp_sub`: the difference identity between two evolutions
  (`cor:time_ordered_distance_bound`).

Linear ODE uniqueness is provided by `FQFP.Analysis.ODE.Algebra`.
-/

@[expose] public section

open scoped RealScalar

namespace TrotterError

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedSpace ℝ 𝔸]

end TrotterError

namespace TrotterError

open NormedSpace
open scoped Topology BigOperators Interval

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-! ### The Dyson series -/

/-- The `n`-th term of the Dyson (Neumann/Picard) series for the time-ordered exponential:
`D₀ = 1` and `D_{n+1}(t) = ∫ τ in t₁..t, H τ * D_n τ`. The oriented integral runs
forward for `t ≥ t₁` and defines the term for every `t : ℝ`. -/
noncomputable def dysonTerm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (H : ℝ → 𝔸) (t₁ : ℝ) : ℕ → ℝ → 𝔸
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ τ in t₁..t, H τ * dysonTerm H t₁ n τ

/-- The time-ordered exponential `exp_T(∫_{t₁}^{t₂} H(τ) dτ)`, defined for a continuous
generator `H` as the sum of the Dyson series. For `t₁ ≤ t₂` this is the unique solution of
`U' = H·U`, `U(t₁) = 1`; for `t₂ < t₁` it is the inverse evolution (a theorem, not
built into the definition). -/
noncomputable def timeOrderedExp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (H : ℝ → 𝔸) (t₁ t₂ : ℝ) : 𝔸 :=
  ∑' n : ℕ, dysonTerm H t₁ n t₂

/-! ### Continuity of the Dyson terms -/

/-- Each Dyson term `D_n` is continuous (as a function of `t`) when `H` is continuous. -/
lemma continuous_dysonTerm (H : ℝ → 𝔸) (hH : Continuous H) (t₁ : ℝ) (n : ℕ) :
    Continuous (dysonTerm H t₁ n) := by
  induction n with
  | zero => simpa [dysonTerm] using continuous_const
  | succ n ih =>
      have hg : Continuous fun τ : ℝ => H τ * dysonTerm H t₁ n τ := hH.mul ih
      rw [dysonTerm]
      exact (intervalIntegral.differentiable_integral_of_continuous hg).continuous

/-! ### Norm bound of the Dyson terms -/

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- The `n`-th Dyson term is bounded by `‖1‖ · |∫_{t₁}^{t} ‖H‖|^n / n!` for all `t` (both
orientations), valid without `NormOneClass`. -/
lemma norm_dysonTerm_le_abs [NormedAlgebra ℝ 𝔸] (H : ℝ → 𝔸) (hH : Continuous H)
    (t₁ : ℝ) (n : ℕ) (t : ℝ) :
    ‖dysonTerm H t₁ n t‖ ≤ ‖(1 : 𝔸)‖ * |∫ u in t₁..t, ‖H u‖| ^ n / Nat.factorial n := by
  induction n generalizing t with
  | zero => simp [dysonTerm]
  | succ n ih =>
      rw [dysonTerm]
      let f := fun τ => ‖H τ‖ * |∫ u in t₁..τ, ‖H u‖| ^ n / n.factorial
      calc
        _ ≤ |∫ τ in t₁..t, ‖(1 : 𝔸)‖ * f τ| := by
          apply intervalIntegral.norm_integral_le_abs_of_norm_le _
            ((by fun_prop : Continuous fun τ => ‖(1 : 𝔸)‖ * f τ).intervalIntegrable t₁ t)
          filter_upwards with τ
          simpa only [f, ← mul_div_assoc, mul_left_comm] using
            norm_mul_le_of_le (le_rfl : ‖H τ‖ ≤ ‖H τ‖) (ih τ)
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
          dsimp only [f]
          rw [abs_integral_mul_abs_integral_pow_div_factorial _ hH.norm
            (fun _ => norm_nonneg _) t₁ t n, mul_div_assoc]

/-- The Dyson series is summable for all `t₁ t₂` (both orientations), without `NormOneClass`. -/
lemma summable_dysonTerm_abs (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    Summable (fun n : ℕ => dysonTerm H t₁ n t₂) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial |(∫ τ in t₁..t₂, ‖H τ‖)|).mul_left ‖(1 : 𝔸)‖) ?_
  intro n
  simpa [mul_div_assoc'] using norm_dysonTerm_le_abs H hH t₁ n t₂

/-! ### The norm bound -/

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- `lem:time_ordered_norm_bound`: `‖exp_T H t₁ t₂‖ ≤ Real.exp |∫ τ in t₁..t₂, ‖H τ‖|`
(the two-sided form, valid for both time orderings). -/
lemma timeOrderedExp_norm_le [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
    (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    ‖timeOrderedExp H t₁ t₂‖ ≤ Real.exp |∫ τ in t₁..t₂, ‖H τ‖| := by
  rw [timeOrderedExp]
  refine tsum_of_norm_bounded (f := fun n : ℕ => dysonTerm H t₁ n t₂)
    (g := fun n : ℕ => |∫ τ in t₁..t₂, ‖H τ‖| ^ n / Nat.factorial n)
    (a := Real.exp |∫ τ in t₁..t₂, ‖H τ‖|) ?_ ?_
  · simpa only [Real.exp_eq_exp_ℝ] using
      expSeries_div_hasSum_exp |∫ τ in t₁..t₂, ‖H τ‖|
  · intro n
    simpa using norm_dysonTerm_le_abs H hH t₁ n t₂

/-! ### The initial condition -/

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- `exp_T H t₁ t₁ = 1`: the `D₀` term is `1` and all higher terms vanish because the
interval `[t₁, t₁]` has integral `0`. -/
lemma timeOrderedExp_initial [NormedAlgebra ℝ 𝔸] (H : ℝ → 𝔸) (t₁ : ℝ) :
    timeOrderedExp H t₁ t₁ = 1 := by
  rw [timeOrderedExp, tsum_eq_single (0 : ℕ)]
  · simp [dysonTerm]
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [dysonTerm]

/-! ### Continuity of the solution -/

/-- On a compact set of final times, a single summable sequence bounds the Dyson terms. -/
private lemma exists_summable_bound_dysonTerm (H : ℝ → 𝔸) (hH : Continuous H) (t₁ : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n t, t ∈ K → ‖dysonTerm H t₁ n t‖ ≤ u n := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun t => ∫ τ in t₁..t, ‖H τ‖)
    (intervalIntegral.differentiable_integral_of_continuous hH.norm).continuous.continuousOn
  refine ⟨fun n => ‖(1 : 𝔸)‖ * (M ^ n / n.factorial),
    (Real.summable_pow_div_factorial M).mul_left _, ?_⟩
  intro n t ht
  apply (norm_dysonTerm_le_abs H hH t₁ n t).trans
  dsimp only
  rw [mul_div_assoc]
  gcongr
  exact hM t ht

/-- For continuous `H`, the solution `t ↦ exp_T H t₁ t` is continuous. The Dyson series
converges locally uniformly (its sup norm on any compact interval is summable), so its sum
is continuous. -/
lemma continuous_timeOrderedExp (H : ℝ → 𝔸) (hH : Continuous H) (t₁ : ℝ) :
    Continuous (fun t => timeOrderedExp H t₁ t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_dysonTerm H hH t₁
    (isCompact_Icc (a := t - 1) (b := t + 1))
  have hc := continuousOn_tsum (fun n => (continuous_dysonTerm H hH t₁ n).continuousOn) hu hbound
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-! ### The integral equation -/

/-- `eq:int_eq` (prelim.tex:58): the integral equation
`exp_T H t₁ t₂ = 1 + ∫ τ in t₁..t₂, H τ * exp_T H t₁ τ`.
The proof commutes the `tsum` with the interval integral via the dominated convergence
theorem for series, using the two-sided termwise bound `norm_dysonTerm_le_abs`. -/
lemma timeOrderedExp_eq_integral (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    timeOrderedExp H t₁ t₂ = 1 + ∫ τ in t₁..t₂, H τ * timeOrderedExp H t₁ τ := by
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_dysonTerm H hH t₁
    (isCompact_uIcc (a := t₁) (b := t₂))
  have hDCT : HasSum (fun n : ℕ => ∫ τ in t₁..t₂, H τ * dysonTerm H t₁ n τ)
      (∫ τ in t₁..t₂, H τ * timeOrderedExp H t₁ τ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n τ => ‖H τ‖ * u n)
    · exact fun n => (hH.mul (continuous_dysonTerm H hH t₁ n)).aestronglyMeasurable
    · exact fun n => Filter.Eventually.of_forall fun τ hτ =>
        norm_mul_le_of_le le_rfl (hbound n τ (Set.uIoc_subset_uIcc hτ))
    · exact Filter.Eventually.of_forall fun τ _ => hu.mul_left ‖H τ‖
    · simp_rw [hu.tsum_mul_left]
      exact (hH.norm.mul continuous_const).intervalIntegrable t₁ t₂
    · exact Filter.Eventually.of_forall fun τ _ =>
        (summable_dysonTerm_abs H hH t₁ τ).hasSum.mul_left _
  rw [timeOrderedExp, (summable_dysonTerm_abs H hH t₁ t₂).tsum_eq_zero_add]
  simpa only [dysonTerm] using congrArg (fun x : 𝔸 => 1 + x) hDCT.tsum_eq

/-! ### Derivative with respect to the upper limit -/

/-- `prelim.tex:44-49` (first rule): derivative with respect to the upper limit
`∂/∂t₂ exp_T(∫_{t₁}^{t₂} H) = H(t₂) · exp_T(∫_{t₁}^{t₂} H)`.
Follows from the integral equation and `intervalIntegral.integral_hasDerivAt_right`. -/
lemma timeOrderedExp_hasDerivAt (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    HasDerivAt (fun s => timeOrderedExp H t₁ s) (H t₂ * timeOrderedExp H t₁ t₂) t₂ := by
  have hfcont : Continuous (fun τ => H τ * timeOrderedExp H t₁ τ) :=
    hH.mul (continuous_timeOrderedExp H hH t₁)
  have hderiv_integral : HasDerivAt (fun s => ∫ τ in t₁..s, H τ * timeOrderedExp H t₁ τ)
      (H t₂ * timeOrderedExp H t₁ t₂) t₂ :=
    intervalIntegral.integral_hasDerivAt_right (hfcont.intervalIntegrable t₁ t₂)
      hfcont.aestronglyMeasurable.stronglyMeasurableAtFilter hfcont.continuousAt
  have heq : (fun s => timeOrderedExp H t₁ s) =
      fun s => 1 + ∫ τ in t₁..s, H τ * timeOrderedExp H t₁ τ := by
    funext s
    rw [timeOrderedExp_eq_integral H hH t₁ s]
  rw [heq]
  exact hderiv_integral.const_add 1

/-! ### The multiplicative property -/

/-- `prelim.tex:52`: the multiplicative property
`exp_T H t₁ t₃ = exp_T H t₂ t₃ · exp_T H t₁ t₂`. Both sides solve the ODE `U' = H·U` and agree
at `t₂`, so they are equal by `ode_solution_unique`. -/
lemma timeOrderedExp_mul (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ t₃ : ℝ) :
    timeOrderedExp H t₁ t₃ = timeOrderedExp H t₂ t₃ * timeOrderedExp H t₁ t₂ := by
  have hf : ∀ t, HasDerivAt (fun s => timeOrderedExp H t₁ s) (H t * timeOrderedExp H t₁ t) t :=
    fun t => timeOrderedExp_hasDerivAt H hH t₁ t
  have hg : ∀ t, HasDerivAt (fun s => timeOrderedExp H t₂ s * timeOrderedExp H t₁ t₂)
      (H t * (timeOrderedExp H t₂ t * timeOrderedExp H t₁ t₂)) t := by
    intro t
    simpa [mul_assoc] using
      (timeOrderedExp_hasDerivAt H hH t₂ t).mul_const (timeOrderedExp H t₁ t₂)
  have heq : timeOrderedExp H t₁ t₂ =
      timeOrderedExp H t₂ t₂ * timeOrderedExp H t₁ t₂ := by
    rw [timeOrderedExp_initial H t₂, one_mul]
  exact congr_fun (ode_solution_unique H hH hf hg t₂ heq) t₃

/-! ### Invertibility -/

/-- The inverse evolution: `exp_T H t₁ t₂ · exp_T H t₂ t₁ = 1`. -/
lemma timeOrderedExp_mul_inv_self (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    timeOrderedExp H t₁ t₂ * timeOrderedExp H t₂ t₁ = 1 := by
  have h := timeOrderedExp_mul H hH t₂ t₁ t₂
  rw [timeOrderedExp_initial H t₂] at h
  exact h.symm

/-- The inverse evolution, other side: `exp_T H t₂ t₁ · exp_T H t₁ t₂ = 1`. -/
lemma timeOrderedExp_inv_mul_self (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    timeOrderedExp H t₂ t₁ * timeOrderedExp H t₁ t₂ = 1 :=
  timeOrderedExp_mul_inv_self H hH t₂ t₁

private noncomputable def timeOrderedExpUnit (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) : 𝔸ˣ :=
  ⟨timeOrderedExp H t₁ t₂, timeOrderedExp H t₂ t₁,
    timeOrderedExp_mul_inv_self H hH t₁ t₂, timeOrderedExp_inv_mul_self H hH t₁ t₂⟩

/-- Every time-ordered exponential is a unit. -/
lemma isUnit_timeOrderedExp (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    IsUnit (timeOrderedExp H t₁ t₂) := (timeOrderedExpUnit H hH t₁ t₂).isUnit

/-- Inverting a time-ordered exponential exchanges its initial and final times. -/
lemma inverse_timeOrderedExp (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    Ring.inverse (timeOrderedExp H t₁ t₂) = timeOrderedExp H t₂ t₁ :=
  Ring.inverse_unit (timeOrderedExpUnit H hH t₁ t₂)

/-! ### Constant generator -/

/-- For the constant generator, the `n`-th Dyson term is `(n!⁻¹ : ℝ) • ((t - t₁) • H)^n`. -/
lemma dysonTerm_const (H : 𝔸) (t₁ : ℝ) (n : ℕ) (t : ℝ) :
    dysonTerm (fun _ : ℝ => H) t₁ n t = (Nat.factorial n : ℝ)⁻¹ • ((t - t₁) • H) ^ n := by
  induction n generalizing t with
  | zero => simp [dysonTerm]
  | succ n ih =>
      simp_rw [dysonTerm, ih, smul_pow, mul_smul_comm, ← pow_succ' H n]
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul_const, integral_sub_pow,
        smul_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      congr 1
      ring

/-- `prelim.tex:41` (the paper states the `0 → t` case `e^{tH}`; this is its arbitrary-interval
form): for the constant generator, the time-ordered exponential is the ordinary matrix
exponential `exp ((t₂ - t₁) • H)`. Proved directly from the Dyson series. -/
lemma timeOrderedExp_const (H : 𝔸) (t₁ t₂ : ℝ) :
    timeOrderedExp (fun _ => H) t₁ t₂ = exp ((t₂ - t₁) • H) := by
  rw [timeOrderedExp, NormedSpace.exp_eq_tsum ℝ]
  apply tsum_congr
  intro n
  rw [dysonTerm_const H t₁ n t₂]

/-! ### Derivative with respect to the lower limit -/

/-- `prelim.tex:44-49` (second rule): derivative with respect to the lower limit
`∂/∂t₁ exp_T(∫_{t₁}^{t₂} H) = -exp_T(∫_{t₁}^{t₂} H) · H(t₁)`.

By the inverse relation, `exp_T H s t₂ = (exp_T H t₂ s)⁻¹`, so the result follows from the
derivative of the (ring) inversion `hasFDerivAt_ringInverse` composed with the upper-limit
derivative `timeOrderedExp_hasDerivAt`. -/
lemma timeOrderedExp_hasDerivAt_lower (H : ℝ → 𝔸) (hH : Continuous H) (t₁ t₂ : ℝ) :
    HasDerivAt (fun s => timeOrderedExp H s t₂) (-(timeOrderedExp H t₁ t₂ * H t₁)) t₁ := by
  let u := timeOrderedExpUnit H hH t₂ t₁
  have hderiv : HasDerivAt (Ring.inverse ∘ fun s => timeOrderedExp H t₂ s)
      (-(timeOrderedExp H t₁ t₂ * H t₁)) t₁ := by
    have H₁ : HasFDerivAt Ring.inverse _ (u : 𝔸) := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have H₂ : HasDerivAt (fun s => timeOrderedExp H t₂ s) (H t₁ * timeOrderedExp H t₂ t₁) t₁ :=
      timeOrderedExp_hasDerivAt H hH t₂ t₁
    have hu_inv : ((u⁻¹ : 𝔸ˣ) : 𝔸) = timeOrderedExp H t₁ t₂ := rfl
    simpa [hu_inv, mul_assoc, timeOrderedExp_inv_mul_self H hH t₁ t₂] using
      (H₁.comp_hasDerivAt t₁ H₂)
  have hfun : (fun s => timeOrderedExp H s t₂) = Ring.inverse ∘ fun s => timeOrderedExp H t₂ s :=
    funext fun s => (inverse_timeOrderedExp H hH t₂ s).symm
  rwa [hfun]

/-! ### Continuity in the lower limit -/

/-- For continuous `H`, the time-ordered exponential `t ↦ exp_T H t t₂` is continuous in its lower
limit. -/
lemma continuous_timeOrderedExp_lower (H : ℝ → 𝔸) (hH : Continuous H) (t₂ : ℝ) :
    Continuous (fun t => timeOrderedExp H t t₂) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (timeOrderedExp_hasDerivAt_lower H hH t t₂).continuousAt

/-! ### Duhamel / variation of parameters -/

/-- The Duhamel (variation-of-parameters) particular integral factors through the forward evolution:
`∫ τ in t₀..t, exp_T H τ t · R τ = exp_T H t₀ t · ∫ τ in t₀..t, exp_T H τ t₀ · R τ`, using the
multiplicative property `exp_T H τ t = exp_T H t₀ t · exp_T H τ t₀`. -/
lemma duhamelParticular_factor (H R : ℝ → 𝔸) (hH : Continuous H) (hR : Continuous R)
    (t₀ t : ℝ) :
    (∫ τ in t₀..t, timeOrderedExp H τ t * R τ) =
      timeOrderedExp H t₀ t * ∫ τ in t₀..t, timeOrderedExp H τ t₀ * R τ := by
  calc
    (∫ τ in t₀..t, timeOrderedExp H τ t * R τ)
        = ∫ τ in t₀..t, (timeOrderedExp H t₀ t * timeOrderedExp H τ t₀) * R τ := by
            apply intervalIntegral.integral_congr_uIoo
            intro τ hτ
            simp [timeOrderedExp_mul H hH τ t₀ t]
    _ = ∫ τ in t₀..t, timeOrderedExp H t₀ t * (timeOrderedExp H τ t₀ * R τ) := by
            apply intervalIntegral.integral_congr_uIoo
            intro τ hτ
            simp [mul_assoc]
    _ = timeOrderedExp H t₀ t * ∫ τ in t₀..t, timeOrderedExp H τ t₀ * R τ := integral_mul_left
            (timeOrderedExp H t₀ t) (fun τ => timeOrderedExp H τ t₀ * R τ)
              ((continuous_timeOrderedExp_lower H hH t₀).mul hR) t₀ t

/-- The Duhamel particular solution `t ↦ ∫ τ in t₀..t, exp_T H τ t · R τ` solves the inhomogeneous
ODE with zero initial value: its derivative is `R t + H t · (that integral)`. -/
lemma duhamelParticular_hasDerivAt (H R : ℝ → 𝔸) (hH : Continuous H) (hR : Continuous R)
    (t₀ t : ℝ) :
    HasDerivAt (fun s => ∫ τ in t₀..s, timeOrderedExp H τ s * R τ)
      (R t + H t * ∫ τ in t₀..t, timeOrderedExp H τ t * R τ) t := by
  let Ψ : ℝ → 𝔸 := fun s => ∫ τ in t₀..s, timeOrderedExp H τ t₀ * R τ
  have hfeq : (fun s => ∫ τ in t₀..s, timeOrderedExp H τ s * R τ) =
      fun s => timeOrderedExp H t₀ s * Ψ s := by
    funext s
    exact duhamelParticular_factor H R hH hR t₀ s
  have hΨderiv : HasDerivAt Ψ (timeOrderedExp H t t₀ * R t) t := by
    have hcont : Continuous (fun τ => timeOrderedExp H τ t₀ * R τ) :=
      (continuous_timeOrderedExp_lower H hH t₀).mul hR
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₀ t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hderiv : HasDerivAt (fun s => timeOrderedExp H t₀ s * Ψ s)
      (H t * (timeOrderedExp H t₀ t * Ψ t) + R t) t := by
    have h1 := (timeOrderedExp_hasDerivAt H hH t₀ t).mul hΨderiv
    have hderiv_eq : (H t * timeOrderedExp H t₀ t) * Ψ t +
          timeOrderedExp H t₀ t * (timeOrderedExp H t t₀ * R t)
        = H t * (timeOrderedExp H t₀ t * Ψ t) + R t := by
      rw [mul_assoc, ← mul_assoc (timeOrderedExp H t₀ t) (timeOrderedExp H t t₀) (R t),
        timeOrderedExp_mul_inv_self H hH t₀ t, one_mul]
    exact hderiv_eq ▸ h1
  rw [hfeq]
  simpa [duhamelParticular_factor H R hH hR t₀ t, add_comm] using hderiv

/-- The closed-form solution of `U' = H · U + R`, `U 0 = U₀`, satisfies the ODE: its derivative is
`H t · (that expression) + R t`. -/
lemma timeOrderedExp_duhamel_hasDerivAt (H R : ℝ → 𝔸) (hH : Continuous H) (hR : Continuous R)
    (U₀ : 𝔸) (t : ℝ) :
    HasDerivAt (fun s => timeOrderedExp H 0 s * U₀ + ∫ τ in 0..s, timeOrderedExp H τ s * R τ)
      (H t * (timeOrderedExp H 0 t * U₀ + ∫ τ in 0..t, timeOrderedExp H τ t * R τ) + R t) t := by
  have hhom := (timeOrderedExp_hasDerivAt H hH 0 t).mul_const U₀
  have hpart := duhamelParticular_hasDerivAt H R hH hR 0 t
  have hsum := hhom.add hpart
  have hderiv_eq : (H t * timeOrderedExp H 0 t) * U₀ +
        (R t + H t * ∫ τ in 0..t, timeOrderedExp H τ t * R τ)
      = H t * (timeOrderedExp H 0 t * U₀ + ∫ τ in 0..t, timeOrderedExp H τ t * R τ) + R t := by
    rw [mul_add, ← mul_assoc]
    abel
  exact hderiv_eq ▸ hsum

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- The closed-form solution of `U' = H · U + R` has initial value `U₀`. -/
lemma timeOrderedExp_duhamel_initial [NormedAlgebra ℝ 𝔸] (H R : ℝ → 𝔸) (U₀ : 𝔸) :
    timeOrderedExp H 0 0 * U₀ + ∫ τ in 0..0, timeOrderedExp H τ 0 * R τ = U₀ := by
  rw [timeOrderedExp_initial H 0, one_mul, intervalIntegral.integral_same, add_zero]

/-- `lem:td_Duhamel` (variation of parameters): the unique solution of `U' = H · U + R`,
`U 0 = U₀`, is `exp_T(∫₀ᵗ H) · U₀ + ∫ τ in 0..t, exp_T(∫_τ^t H) · R τ`. -/
lemma timeOrderedExp_duhamel (H R : ℝ → 𝔸) (hH : Continuous H) (hR : Continuous R)
    {U : ℝ → 𝔸} (U₀ : 𝔸) (hU : ∀ t, HasDerivAt U (H t * U t + R t) t) (hU0 : U 0 = U₀) (t : ℝ) :
    U t = timeOrderedExp H 0 t * U₀ + ∫ τ in 0..t, timeOrderedExp H τ t * R τ := by
  let F : ℝ → 𝔸 := fun s => timeOrderedExp H 0 s * U₀ + ∫ τ in 0..s, timeOrderedExp H τ s * R τ
  have hF : ∀ s, HasDerivAt F (H s * F s + R s) s := by
    intro s
    simpa [F] using timeOrderedExp_duhamel_hasDerivAt H R hH hR U₀ s
  have hF0 : F 0 = U₀ := by
    simpa [F] using timeOrderedExp_duhamel_initial H R U₀
  simpa [F] using congr_fun
    (ode_inhomogeneous_solution_unique H R hH hU hF 0 (hU0.trans hF0.symm)) t

/-- Variation of parameters for a constant generator, expressed using ordinary exponentials. -/
lemma exp_duhamel (H : 𝔸) {R U : ℝ → 𝔸} {U₀ : 𝔸} (hR : Continuous R)
    (hU : ∀ t, HasDerivAt U (H * U t + R t) t) (hU0 : U 0 = U₀) (t : ℝ) :
    U t = exp (t • H) * U₀ + ∫ τ in 0..t, exp ((t - τ) • H) * R τ := by
  simpa only [timeOrderedExp_const, sub_zero] using
    timeOrderedExp_duhamel (fun _ => H) R continuous_const hR U₀ hU hU0 t

/-! ### Interaction picture -/

/-- `lem:interaction_picture` (time-ordered evolution in the interaction picture):
`exp_T(∫₀ᵗ (A + B)) = exp_T(∫₀ᵗ A) · exp_T(∫₀ᵗ (exp_T A τ 0 · B τ · exp_T A 0 τ))`. -/
lemma timeOrderedExp_interaction_picture (A B : ℝ → 𝔸) (hA : Continuous A) (hB : Continuous B)
    (t : ℝ) :
    timeOrderedExp (fun τ => A τ + B τ) 0 t =
      timeOrderedExp A 0 t * timeOrderedExp (fun τ =>
        timeOrderedExp A τ 0 * B τ * timeOrderedExp A 0 τ) 0 t := by
  let H : ℝ → 𝔸 := fun τ => A τ + B τ
  let Bt : ℝ → 𝔸 := fun τ => timeOrderedExp A τ 0 * B τ * timeOrderedExp A 0 τ
  have hH : Continuous H := hA.add hB
  have hBt : Continuous Bt :=
    ((continuous_timeOrderedExp_lower A hA 0).mul hB).mul (continuous_timeOrderedExp A hA 0)
  have hUderiv : ∀ s, HasDerivAt (fun r => timeOrderedExp A 0 r * timeOrderedExp Bt 0 r)
      (H s * (timeOrderedExp A 0 s * timeOrderedExp Bt 0 s)) s := by
    intro s
    have h1 := (timeOrderedExp_hasDerivAt A hA 0 s).mul (timeOrderedExp_hasDerivAt Bt hBt 0 s)
    have hkey : (A s * timeOrderedExp A 0 s) * timeOrderedExp Bt 0 s
        + timeOrderedExp A 0 s * (Bt s * timeOrderedExp Bt 0 s)
        = (A s + B s) * (timeOrderedExp A 0 s * timeOrderedExp Bt 0 s) := by
      rw [add_mul]
      congr 1
      · rw [mul_assoc]
      · let E : 𝔸 := timeOrderedExp A 0 s
        let Ei : 𝔸 := timeOrderedExp A s 0
        let F : 𝔸 := timeOrderedExp Bt 0 s
        have hBts : Bt s = Ei * B s * E := rfl
        have hEi : E * Ei = 1 := by
          simpa [E, Ei] using timeOrderedExp_mul_inv_self A hA 0 s
        change E * (Bt s * F) = B s * (E * F)
        rw [hBts]
        calc
          E * ((Ei * B s * E) * F)
              = E * ((Ei * B s) * (E * F)) :=
                  congrArg (fun x => E * x) (mul_assoc (Ei * B s) E F)
          _ = (E * (Ei * B s)) * (E * F) := (mul_assoc E (Ei * B s) (E * F)).symm
          _ = ((E * Ei) * B s) * (E * F) :=
                  congrArg (fun x => x * (E * F)) ((mul_assoc E Ei (B s)).symm)
          _ = B s * (E * F) := by rw [hEi, one_mul]
    simpa [H] using (hkey ▸ h1)
  have hLHSderiv : ∀ s, HasDerivAt (fun r => timeOrderedExp H 0 r) (H s * timeOrderedExp H 0 s) s :=
    fun s => timeOrderedExp_hasDerivAt H hH 0 s
  have hU0 : timeOrderedExp A 0 0 * timeOrderedExp Bt 0 0 = 1 := by
    rw [timeOrderedExp_initial A 0, timeOrderedExp_initial Bt 0, mul_one]
  have huniq := ode_solution_unique H hH hLHSderiv hUderiv 0
    (by rw [timeOrderedExp_initial H 0, hU0])
  simpa [H, Bt] using congr_fun huniq t

/-! ### Fundamental theorem of time-ordered evolution -/

/-- For continuous `H`, the solution `t ↦ exp_T H t₁ t` is `C¹`. -/
lemma contDiff_timeOrderedExp (H : ℝ → 𝔸) (hH : Continuous H) (t₁ : ℝ) :
    ContDiff ℝ 1 (fun t => timeOrderedExp H t₁ t) := by
  rw [contDiff_one_iff_deriv]
  constructor
  · intro t
    exact (timeOrderedExp_hasDerivAt H hH t₁ t).differentiableAt
  · have hderiv :
        deriv (fun t => timeOrderedExp H t₁ t) = fun t => H t * timeOrderedExp H t₁ t := by
      funext t
      exact (timeOrderedExp_hasDerivAt H hH t₁ t).deriv
    rw [hderiv]
    exact hH.mul (continuous_timeOrderedExp H hH t₁)

/-- (⇒) of `lem:fte`: a `C¹` function that is pointwise a unit is generated by the continuous
generator `H t = deriv U t * Ring.inverse (U t)`. -/
lemma fundamentalTheorem_timeOrderedExp_of_isUnit (U : ℝ → 𝔸) (hU : ContDiff ℝ 1 U)
    (hunit : ∀ t, IsUnit (U t)) :
    IsUnit (U 0) ∧ ∃ H : ℝ → 𝔸, Continuous H ∧ ∀ t, U t = timeOrderedExp H 0 t * U 0 := by
  refine ⟨hunit 0, ?_⟩
  let H : ℝ → 𝔸 := fun t => deriv U t * Ring.inverse (U t)
  have hInvCont : Continuous (fun t => Ring.inverse (U t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (differentiableAt_inverse (𝕜 := ℝ) (hunit t)).continuousAt.comp
      hU.continuous.continuousAt
  have hH : Continuous H := (contDiff_one_iff_deriv.mp hU).2.mul hInvCont
  have hHasDeriv : ∀ t, HasDerivAt U (H t * U t) t := by
    intro t
    have hd : HasDerivAt U (deriv U t) t := ((contDiff_one_iff_deriv.mp hU).1 t).hasDerivAt
    have hkey : (deriv U t * Ring.inverse (U t)) * U t = deriv U t := by
      rw [mul_assoc, Ring.inverse_mul_cancel (U t) (hunit t), mul_one]
    simpa [H, hkey] using hd
  have hTODeriv : ∀ t, HasDerivAt (fun s => timeOrderedExp H 0 s * U 0)
      (H t * (timeOrderedExp H 0 t * U 0)) t := by
    intro t
    simpa [mul_assoc] using (timeOrderedExp_hasDerivAt H hH 0 t).mul_const (U 0)
  have heq0 : U 0 = timeOrderedExp H 0 0 * U 0 := by
    rw [timeOrderedExp_initial H 0, one_mul]
  refine ⟨H, hH, ?_⟩
  intro t
  exact congr_fun (ode_solution_unique H hH hHasDeriv hTODeriv 0 heq0) t

/-- (⇐) of `lem:fte`: `t ↦ exp_T H 0 t · U 0` is `C¹` and pointwise a unit when `U 0` is a unit. -/
lemma fundamentalTheorem_timeOrderedExp_of_timeOrderedExp (U : ℝ → 𝔸) (hU0 : IsUnit (U 0))
    (H : ℝ → 𝔸) (hH : Continuous H) (hEq : ∀ t, U t = timeOrderedExp H 0 t * U 0) :
    ContDiff ℝ 1 U ∧ ∀ t, IsUnit (U t) := by
  refine ⟨?_, ?_⟩
  · have hUfun : U = fun t => timeOrderedExp H 0 t * U 0 := by
      funext t; exact hEq t
    exact hUfun ▸ (contDiff_timeOrderedExp H hH 0).mul contDiff_const
  · intro t
    exact hEq t ▸ (isUnit_timeOrderedExp H hH 0 t).mul hU0

/-- `lem:fte` (fundamental theorem of time-ordered evolution): `U` is `C¹` and pointwise a unit iff
it is `exp_T(∫₀ᵗ H) · U 0` for some continuous `H` and `U 0` is a unit. -/
lemma fundamentalTheorem_timeOrderedExp (U : ℝ → 𝔸) :
    (ContDiff ℝ 1 U ∧ ∀ t, IsUnit (U t)) ↔
      IsUnit (U 0) ∧ ∃ H : ℝ → 𝔸, Continuous H ∧ ∀ t, U t = timeOrderedExp H 0 t * U 0 := by
  constructor
  · rintro ⟨hU, hunit⟩
    exact fundamentalTheorem_timeOrderedExp_of_isUnit U hU hunit
  · rintro ⟨hU0, H, hH, hEq⟩
    exact fundamentalTheorem_timeOrderedExp_of_timeOrderedExp U hU0 H hH hEq

/-- The generator in the fundamental theorem is unique: any two continuous generators `H₁, H₂`
with `U t = exp_T Hᵢ 0 t · U 0` coincide (they both equal `deriv U · Ring.inverse (U ·)`). -/
lemma fundamentalTheorem_timeOrderedExp_unique (U : ℝ → 𝔸) (hU0 : IsUnit (U 0))
    (H₁ H₂ : ℝ → 𝔸) (hH₁ : Continuous H₁) (hH₂ : Continuous H₂)
    (hEq₁ : ∀ t, U t = timeOrderedExp H₁ 0 t * U 0)
    (hEq₂ : ∀ t, U t = timeOrderedExp H₂ 0 t * U 0) :
    H₁ = H₂ := by
  funext t
  have hUt : IsUnit (U t) := hEq₁ t ▸ (isUnit_timeOrderedExp H₁ hH₁ 0 t).mul hU0
  have hderiv (H : ℝ → 𝔸) (hH : Continuous H)
      (hEq : ∀ s, U s = timeOrderedExp H 0 s * U 0) :
      HasDerivAt U (H t * U t) t := by
    have h := (timeOrderedExp_hasDerivAt H hH 0 t).mul_const (U 0)
    rwa [mul_assoc, ← hEq t, ← funext hEq] at h
  exact hUt.mul_right_cancel ((hderiv H₁ hH₁ hEq₁).unique (hderiv H₂ hH₂ hEq₂))

/-! ### Unitary evolution for skew generators -/

/-- The time-ordered exponential of a pointwise skew-adjoint generator is unitary.
The proof shows `W t := star (U t) * U t` (with `U t := exp_T H t₁ t`) has derivative `0`, so `W`
is constant and `W t₂ = W t₁ = 1`. Together with invertibility, this implies unitarity. -/
lemma timeOrderedExp_mem_unitary_of_skewAdjoint
    [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
    (H : ℝ → 𝔸) (hH : Continuous H) (hskew : ∀ τ, star (H τ) = -H τ) (t₁ t₂ : ℝ) :
    timeOrderedExp H t₁ t₂ ∈ unitary 𝔸 := by
  let U : ℝ → 𝔸 := fun t => timeOrderedExp H t₁ t
  let W : ℝ → 𝔸 := fun t => star (U t) * U t
  have hUderiv : ∀ t, HasDerivAt U (H t * U t) t := fun t =>
    timeOrderedExp_hasDerivAt H hH t₁ t
  have hWderiv (t : ℝ) : HasDerivAt W 0 t := by
    simpa only [W, Pi.mul_def, star_mul, hskew t, mul_neg, neg_mul, mul_assoc, neg_add_cancel] using
      (hUderiv t).star.mul (hUderiv t)
  apply IsUnit.mem_unitary_of_star_mul_self (isUnit_timeOrderedExp H hH t₁ t₂)
  have hconst := is_const_of_deriv_eq_zero (fun t => (hWderiv t).differentiableAt)
    (fun t => (hWderiv t).deriv) t₂ t₁
  simpa only [W, U, timeOrderedExp_initial, star_one, mul_one] using hconst

/-- `lem:time_ordered_norm_bound` (item 2): the evolution of a skew-adjoint generator has norm one
in a nontrivial C*-algebra. -/
lemma timeOrderedExp_norm_eq_one_of_skewAdjoint
    [StarRing 𝔸] [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (H : ℝ → 𝔸) (hH : Continuous H) (hskew : ∀ τ, star (H τ) = -H τ) (t₁ t₂ : ℝ) :
    ‖timeOrderedExp H t₁ t₂‖ = 1 :=
  CStarRing.norm_of_mem_unitary (timeOrderedExp_mem_unitary_of_skewAdjoint H hH hskew t₁ t₂)

/-! ### Difference of two time-ordered exponentials -/

/-- `cor:time_ordered_distance_bound` (difference representation): the difference of two
time-ordered exponentials equals the Duhamel integral
`∫ τ in t₁..t₂, exp_T(G,τ,t₂) · (H τ − G τ) · exp_T(H,t₁,τ)`.
Integrating the derivative of `τ ↦ exp_T G τ t₂ · exp_T H t₁ τ` gives the difference. -/
lemma timeOrderedExp_sub (H G : ℝ → 𝔸) (hH : Continuous H) (hG : Continuous G) (t₁ t₂ : ℝ) :
    timeOrderedExp H t₁ t₂ - timeOrderedExp G t₁ t₂ =
      ∫ τ in t₁..t₂, timeOrderedExp G τ t₂ * (H τ - G τ) * timeOrderedExp H t₁ τ := by
  let U := fun τ => timeOrderedExp G τ t₂
  let V := fun τ => timeOrderedExp H t₁ τ
  have hd (τ : ℝ) : HasDerivAt (fun s => U s * V s) (U τ * (H τ - G τ) * V τ) τ := by
    have h := (timeOrderedExp_hasDerivAt_lower G hG τ t₂).mul (timeOrderedExp_hasDerivAt H hH t₁ τ)
    simpa only [U, V, Pi.mul_def, mul_sub, sub_mul, neg_mul, mul_assoc, neg_add_eq_sub] using h
  have hc := ((continuous_timeOrderedExp_lower G hG t₂).mul (hH.sub hG)).mul
    (continuous_timeOrderedExp H hH t₁)
  simpa only [U, V, timeOrderedExp_initial, one_mul, mul_one] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      (hc.intervalIntegrable t₁ t₂)).symm

/-! ### Distance bounds -/

omit [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] in
/-- Pointwise bound for the integrand of the general distance bound: for `τ` in the unordered
interval between `t₁` and `t₂`,
`‖exp_T(G,τ,t₂) · (H τ − G τ) · exp_T(H,t₁,τ)‖ ≤ Real.exp |∫ ‖H‖+‖G‖| · ‖H τ − G τ‖`. -/
lemma norm_timeOrderedExp_sub_integrand_le [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
    (H G : ℝ → 𝔸) (hH : Continuous H)
    (hG : Continuous G) (t₁ t₂ τ : ℝ) (hτ : τ ∈ Set.uIcc t₁ t₂) :
    ‖timeOrderedExp G τ t₂ * (H τ - G τ) * timeOrderedExp H t₁ τ‖ ≤
      Real.exp |∫ u in t₁..t₂, ‖H u‖ + ‖G u‖| * ‖H τ - G τ‖ := by
  calc
    _ ≤ Real.exp |∫ u in τ..t₂, ‖G u‖| * ‖H τ - G τ‖ * Real.exp |∫ u in t₁..τ, ‖H u‖| :=
      norm_mul_le_of_le (norm_mul_le_of_le (timeOrderedExp_norm_le G hG τ t₂) le_rfl)
        (timeOrderedExp_norm_le H hH t₁ τ)
    _ = Real.exp (|∫ u in τ..t₂, ‖G u‖| + |∫ u in t₁..τ, ‖H u‖|) * ‖H τ - G τ‖ := by
      rw [Real.exp_add, mul_right_comm]
    _ ≤ _ := by
      gcongr
      simpa only [add_comm (‖G _‖) (‖H _‖)] using abs_integral_add_le_abs_integral_of_mem_uIcc
        hG.norm hH.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) t₁ t₂ τ hτ

/-- `cor:time_ordered_distance_bound` (item 1, general):
`‖exp_T(∫ H) − exp_T(∫ G)‖ ≤ |∫ ‖H−G‖| · Real.exp |∫ (‖H‖+‖G‖)|`. -/
lemma timeOrderedExp_dist_le [NormOneClass 𝔸] (H G : ℝ → 𝔸) (hH : Continuous H) (hG : Continuous G)
    (t₁ t₂ : ℝ) :
    ‖timeOrderedExp H t₁ t₂ - timeOrderedExp G t₁ t₂‖ ≤
      |∫ τ in t₁..t₂, ‖H τ - G τ‖| * Real.exp (|∫ τ in t₁..t₂, ‖H τ‖ + ‖G τ‖|) := by
  let K := Real.exp |∫ u in t₁..t₂, ‖H u‖ + ‖G u‖|
  rw [timeOrderedExp_sub H G hH hG]
  calc
    _ ≤ |∫ τ in t₁..t₂, K * ‖H τ - G τ‖| := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le _
        ((continuous_const.mul (hH.sub hG).norm).intervalIntegrable t₁ t₂)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with τ hτ
      exact norm_timeOrderedExp_sub_integrand_le H G hH hG t₁ t₂ τ (Set.uIoc_subset_uIcc hτ)
    _ = _ := by rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        mul_comm]

/-- `cor:time_ordered_distance_bound` (item 2, skew): when `H` and `G` are pointwise
anti-Hermitian, `‖exp_T(∫ H) − exp_T(∫ G)‖ ≤ |∫ ‖H−G‖|`. -/
lemma timeOrderedExp_dist_le_of_skewAdjoint
    [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸]
    (H G : ℝ → 𝔸) (hH : Continuous H) (hG : Continuous G)
    (hHskew : ∀ τ, star (H τ) = -H τ) (hGskew : ∀ τ, star (G τ) = -G τ) (t₁ t₂ : ℝ) :
    ‖timeOrderedExp H t₁ t₂ - timeOrderedExp G t₁ t₂‖ ≤ |∫ τ in t₁..t₂, ‖H τ - G τ‖| := by
  rw [timeOrderedExp_sub H G hH hG]
  simpa only [CStarRing.norm_mul_mem_unitary _
      (timeOrderedExp_mem_unitary_of_skewAdjoint H hH hHskew t₁ _),
    CStarRing.norm_mem_unitary_mul _ (timeOrderedExp_mem_unitary_of_skewAdjoint G hG hGskew _ t₂)]
    using intervalIntegral.norm_integral_le_abs_integral_norm (a := t₁) (b := t₂)
      (f := fun τ => timeOrderedExp G τ t₂ * (H τ - G τ) * timeOrderedExp H t₁ τ)

end TrotterError
