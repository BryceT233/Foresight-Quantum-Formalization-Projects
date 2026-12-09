/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.SpecialFunctions.Integrals.IteratedBounds
public import FQFP.Analysis.Normed.Algebra.Exponential
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Basic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.OrderCondition
public import FQFP.Analysis.Normed.Algebra.RealScalar
import FQFP.Analysis.Normed.Algebra.Power

/-!
# Trotter error with `1`-norm scaling

The `1`-norm bound controls the error of a `p`-th order product formula and gives
the corresponding step count. These are `lem:trotter_error_one_norm_scaling` and
`cor:trotter_number_one_norm_scaling` of arXiv:1912.08854 (§2.3).

Bounds assuming a complete normed `ℚ`-algebra use its canonical real scalar structure
through `open scoped RealScalar`.

## Main results

* `trotter_error_bound_one_norm_scaling`,
  `trotter_error_bound_one_norm_scaling_of_skew_adjoint`: pointwise error bounds.
* `norm_eval_pow_sub_exp_le_of_skewAdjoint`: bound the error after repeated equal steps.
* `norm_eval_pow_sub_exp_le_of_step_bound`: turn a power-law single-step bound into a global bound.
* `trotter_number_one_norm_scaling`: the asymptotic number of steps.
-/

@[expose] public section

namespace TrotterError

open NormedSpace
open Asymptotics
open ProductFormulaData
open scoped Topology BigOperators ContDiff

variable {Υ Γ : ℕ}
variable {𝔸 : Type*} [NormedRing 𝔸]
variable (P : ProductFormulaData Υ Γ)

/-! ### Norm bounds for the derivatives -/

section

open scoped RealScalar

/-- Norm bound for the `(p+1)`-st derivative of `s ↦ exp (s • Σ_i H_i)`, valid for all `s`. -/
lemma norm_iteratedDeriv_exp_sum_le [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] [NormOneClass 𝔸] {ι : Type*} [Fintype ι]
    (H : ι → 𝔸) (p : ℕ) (s : ℝ) :
    ‖iteratedDeriv (p + 1) (fun r : ℝ => exp (r • ∑ i : ι, H i)) s‖ ≤
      (∑ i : ι, ‖H i‖) ^ (p + 1) * Real.exp (|s| * ∑ i : ι, ‖H i‖) := by
  rw [iteratedDeriv_exp_smul_const]
  refine (norm_pow_mul_exp_smul_le _ _ _).trans ?_
  have hsum := norm_sum_le Finset.univ H
  gcongr

/-- Norm bound for the `(p+1)`-st derivative of `s ↦ exp (s • Σ_i H_i)` for `0 ≤ u ≤ 1`, `0 ≤ t`. -/
lemma norm_iteratedDeriv_exp_sum_le_of_nonneg
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    {ι : Type*} [Fintype ι]
    (H : ι → 𝔸) (p : ℕ) (u t : ℝ) (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖iteratedDeriv (p + 1) (fun r : ℝ => exp (r • ∑ i : ι, H i)) (u * t)‖ ≤
      (∑ i : ι, ‖H i‖) ^ (p + 1) * Real.exp (t * ∑ i : ι, ‖H i‖) := by
  refine (norm_iteratedDeriv_exp_sum_le H p (u * t)).trans ?_
  rw [abs_of_nonneg (mul_nonneg hu0 ht)]
  gcongr
  exact mul_le_of_le_one_left ht hu1

private lemma norm_iteratedDeriv_eval_sub_exp_le [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (H : Fin Γ → 𝔸) (k : ℕ) (s : ℝ) {D E : ℝ}
    (hEval : ‖iteratedDeriv k (P.eval H) s‖ ≤ D)
    (hExp : ‖iteratedDeriv k (fun t : ℝ => exp (t • ∑ γ, H γ)) s‖ ≤ E) :
    ‖iteratedDeriv k (fun t : ℝ => P.eval H t - exp (t • ∑ γ, H γ)) s‖ ≤ D + E := by
  change ‖iteratedDeriv k (P.eval H - fun t : ℝ => exp (t • ∑ γ, H γ)) s‖ ≤ _
  rw [iteratedDeriv_sub ((contDiff_eval P H).of_le (mod_cast le_top)).contDiffAt
    ((contDiff_exp_smul_const (∑ γ, H γ)).of_le (mod_cast le_top)).contDiffAt]
  exact norm_sub_le_of_le hEval hExp

/-- The `(p+1)`-st derivative of the error `F = eval − exp` is bounded by the paper's
two-term bound (prelim.tex:186–187), valid for `0 ≤ u ≤ 1`, `0 ≤ t`. -/
lemma norm_iteratedDeriv_F_le
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    (hCoeff : P.CoeffAbsLeOne)
    (H : Fin Γ → 𝔸) (p : ℕ) (u t : ℝ) (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖iteratedDeriv (p + 1) (fun s : ℝ => P.eval H s - exp (s • ∑ γ : Fin Γ, H γ)) (u * t)‖ ≤
      ((Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) * Real.exp (t * (Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖)
        + (∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) * Real.exp (t * ∑ γ : Fin Γ, ‖H γ‖) :=
  norm_iteratedDeriv_eval_sub_exp_le P H (p + 1) (u * t)
    (P.eval_iteratedDeriv_norm_le hCoeff H p u t ht hu0 hu1)
    (norm_iteratedDeriv_exp_sum_le_of_nonneg H p u t ht hu0 hu1)

/-- If the derivatives of orders zero through `p` vanish at `0` and `‖F⁽ᵖ⁺¹⁾(u·t)‖ ≤ D`
for `u ∈ [0,1]`, then `‖F t‖ ≤ t^(p+1)/(p+1)! · D` for `t ≥ 0`
(Taylor's theorem with integral remainder, prelim.tex:168–172). -/
lemma norm_taylor_le_of_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E) (p : ℕ) (hF : ContDiff ℝ (p + 1) F)
    (h0 : ∀ k ≤ p, iteratedDeriv k F 0 = 0) (t : ℝ) (ht : 0 ≤ t) {D : ℝ}
    (hD : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv (p + 1) F (u * t)‖ ≤ D) :
    ‖F t‖ ≤ t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) * D := by
  let C : ℝ := t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)
  have hC : 0 ≤ C := div_nonneg (pow_nonneg ht _) (by positivity)
  have hbound : ‖∫ u in (0 : ℝ)..1, ((1 - u) ^ p * C) • iteratedDeriv (p + 1) F (u * t)‖ ≤
      ∫ u in (0 : ℝ)..1, (1 - u) ^ p * C * D := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · apply Filter.Eventually.of_forall
      intro u hu
      have hw : 0 ≤ (1 - u) ^ p * C := mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) hC
      rw [norm_smul, Real.norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hD u ⟨hu.1.le, hu.2⟩) hw
    · exact (by fun_prop : Continuous (fun u : ℝ => (1 - u) ^ p * C * D)).intervalIntegrable _ _
  rw [taylor_integral_remainder_iteratedDeriv_zero_paper hF h0, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (p + 1 : ℝ))]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  change _ = C * D
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral_one_sub_pow]
  push_cast
  field_simp

/-- For `t ≤ 0` near `0`, the target `(S·t)^{p+1} e^{t·a}` dominates `t^{p+1}`. -/
lemma isBigO_pow_le_target_left {a S : ℝ} (p : ℕ) (hS : 0 < S) (ha : 0 ≤ a) :
    (fun t : ℝ => t ^ (p + 1)) =O[𝓝[≤] (0 : ℝ)]
      (fun t : ℝ => (S * t) ^ (p + 1) * Real.exp (t * a)) := by
  refine IsBigO.of_bound (Real.exp a / S ^ (p + 1)) ?_
  have ht_nonpos : ∀ᶠ t in 𝓝[≤] (0 : ℝ), t ≤ 0 := self_mem_nhdsWithin
  have ht_ge : ∀ᶠ t in 𝓝[≤] (0 : ℝ), -(1 : ℝ) ≤ t :=
    ((eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds).mono
      (fun t ht => le_of_lt ht)
  filter_upwards [ht_nonpos, ht_ge] with t ht0 ht1
  have hgnorm : ‖(S * t) ^ (p + 1) * Real.exp (t * a)‖ =
      S ^ (p + 1) * |t| ^ (p + 1) * Real.exp (t * a) := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg (t * a)),
      abs_mul, abs_of_nonneg hS.le, mul_pow]
  have hexp : 1 ≤ Real.exp a * Real.exp (t * a) := by
    rw [← Real.exp_zero, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha (show 0 ≤ 1 + t by linarith)])
  rw [norm_pow, Real.norm_eq_abs, hgnorm]
  calc
    |t| ^ (p + 1) = 1 * |t| ^ (p + 1) := by ring
    _ ≤ (Real.exp a * Real.exp (t * a)) * |t| ^ (p + 1) := by gcongr
    _ = (Real.exp a / S ^ (p + 1)) * (S ^ (p + 1) * |t| ^ (p + 1) * Real.exp (t * a)) := by
          field_simp [hS.ne']

/-- The paper's explicit bound (eq:trotter_error_one_norm_scaling_bound), simplified to the
target scaling for `0 ≤ t ≤ 1`. -/
lemma paper_bound_le_target (Υ : ℕ) (S : ℝ) (p : ℕ) (t : ℝ) (hS : 0 ≤ S) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) *
        (((Υ : ℝ) * S) ^ (p + 1) * Real.exp (t * (Υ : ℝ) * S) + S ^ (p + 1) * Real.exp (t * S))
      ≤ (S * t) ^ (p + 1) *
          (((Υ : ℝ) ^ (p + 1) * Real.exp ((Υ : ℝ) * S) + Real.exp S) /
            (Nat.factorial (p + 1) : ℝ)) *
        Real.exp (t * (Υ : ℝ) * S) := by
  calc
    _ ≤ t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) *
        (((Υ : ℝ) * S) ^ (p + 1) * Real.exp ((Υ : ℝ) * S) + S ^ (p + 1) * Real.exp S) := by
          gcongr <;> exact mul_le_of_le_one_left (by positivity) ht1
    _ = (S * t) ^ (p + 1) *
        (((Υ : ℝ) ^ (p + 1) * Real.exp ((Υ : ℝ) * S) + Real.exp S) /
          (Nat.factorial (p + 1) : ℝ)) := by
          simp only [mul_pow]
          ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

private theorem norm_eval_sub_exp_le_of_deriv_bound [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (H : Fin Γ → 𝔸) (p : ℕ) (h_order : P.IsOrderOf p H) (t : ℝ) (ht : 0 ≤ t) {D : ℝ}
    (hD : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv (p + 1) (fun s : ℝ => P.eval H s - exp (s • ∑ γ, H γ)) (u * t)‖ ≤ D) :
    ‖P.eval H t - exp (t • ∑ γ, H γ)‖ ≤ t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) * D := by
  let F : ℝ → 𝔸 := fun s => P.eval H s - exp (s • ∑ γ, H γ)
  have hF : ContDiff ℝ ∞ F := (contDiff_eval P H).sub (contDiff_exp_smul_const (∑ γ, H γ))
  exact norm_taylor_le_of_deriv_bound F p (hF.of_le (mod_cast le_top))
    ((isBigO_norm_iff_iteratedDeriv_eq_zero F p hF).mp h_order) t ht hD

/-- `eq:trotter_error_one_norm_scaling_bound`: the explicit pointwise Trotter-error bound,
valid for all `t ≥ 0`. -/
theorem trotter_error_bound_one_norm_scaling
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (p : ℕ) (h_order : P.IsOrderOf p H) :
    ∀ t : ℝ, 0 ≤ t →
      ‖P.eval H t - exp (t • ∑ γ : Fin Γ, H γ)‖ ≤
        t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) *
          (((Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) *
              Real.exp (t * (Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖) +
            (∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) * Real.exp (t * ∑ γ : Fin Γ, ‖H γ‖)) := by
  cases ‹NormedAlgebra ℝ 𝔸› using NormedAlgebra.real_induction
  intro t ht
  exact norm_eval_sub_exp_le_of_deriv_bound P H p h_order t ht fun u hu =>
    norm_iteratedDeriv_F_le P hCoeff H p u t ht hu.1 hu.2

private theorem isBigO_eval_sub_exp_scaled_pow [NormedSpace ℝ 𝔸]
    (H : Fin Γ → 𝔸) (p : ℕ) (h_order : P.IsOrderOf p H) :
    (fun t : ℝ => ‖P.eval H t - exp (t • ∑ γ, H γ)‖) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ => ((∑ γ, ‖H γ‖) * t) ^ (p + 1)) := by
  by_cases hS : (∑ γ, ‖H γ‖) = 0
  · have hnorm := (Finset.sum_eq_zero_iff_of_nonneg (fun γ _ => norm_nonneg (H γ))).mp hS
    have hH (γ : Fin Γ) : H γ = 0 := norm_eq_zero.mp (hnorm γ (Finset.mem_univ γ))
    exact isBigO_of_le _ fun t => by
      simp [ProductFormulaData.eval, ProductFormulaData.evalFactor, ProductFormulaData.generator,
        hH]
  · simpa only [mul_pow] using h_order.const_mul_right (pow_ne_zero (p + 1) hS)

/-- `lem:trotter_error_one_norm_scaling` (general branch): for a `p`-th order product
formula, `‖𝒮(t) − e^{tH}‖ = 𝒪((Σ_γ ‖H_γ‖ t)^{p+1} e^{tΥ Σ_γ ‖H_γ‖})` as `t → 0`. -/
theorem trotter_error_one_norm_scaling
    [NormedSpace ℝ 𝔸]
    (H : Fin Γ → 𝔸) (p : ℕ) (h_order : P.IsOrderOf p H) :
    (fun t : ℝ ↦ ‖P.eval H t - exp (t • ∑ γ : Fin Γ, H γ)‖) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ ((∑ γ : Fin Γ, ‖H γ‖) * t) ^ (p + 1) *
        exp (t * (Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖)) := by
  have h := isTheta_mul_left_of_continuousAt_isUnit (x := (0 : ℝ))
    (U := fun t => exp (t * (Υ : ℝ) * ∑ γ, ‖H γ‖))
    (fun t => ((∑ γ, ‖H γ‖) * t) ^ (p + 1)) (by fun_prop)
    (by simp only [zero_mul, exp_zero, isUnit_one])
  exact (isBigO_eval_sub_exp_scaled_pow P H p h_order).trans
    (h.symm.isBigO.congr_right fun _ => mul_comm _ _)

end

/-- Per-factor norm bound in the anti-Hermitian case: the exponential factor is unitary. -/
lemma norm_factor_le_skew
    [NormedAlgebra ℚ 𝔸] [NormedSpace ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (i : Fin Υ × Fin Γ) (q : ℕ) (u t : ℝ) :
    ‖(P.generator H i) ^ q *
        exp ((u * t * P.coeff i) • H (P.perm i.1 i.2))‖
      ≤ ‖H (P.perm i.1 i.2)‖ ^ q := by
  rw [mul_smul, ← ProductFormulaData.generator, ← ProductFormulaData.evalFactor,
    CStarRing.norm_mul_mem_unitary _ (P.evalFactor_mem_unitary_of_skewAdjoint H h_skew i (u * t))]
  exact (norm_pow_le _ q).trans
    (pow_le_pow_left₀ (norm_nonneg _) (P.norm_generator_le hCoeff H i) q)

/-- The norm of the product in `𝔸` of the derivative factors is bounded by the product of the
per-factor norms, in the anti-Hermitian case (no exponential factor). -/
lemma norm_derivProd_le_skew
    [NormedAlgebra ℚ 𝔸] [NormedSpace ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (q : Fin Υ × Fin Γ → ℕ) (u t : ℝ) :
    ‖P.derivProd H q (u * t)‖ ≤
      ∏ i : Fin Υ × Fin Γ, ‖H (P.perm i.1 i.2)‖ ^ q i := by
  apply P.norm_derivProd_le_of_factor_le
  intro i
  simpa only [evalFactor, generator, mul_smul] using
    norm_factor_le_skew P hCoeff H h_skew i (q i) u t

section

open scoped RealScalar

/-- The `(p+1)`-st derivative of `eval` is bounded by `(Υ·Σ_γ ‖H_γ‖)^{p+1}` in the
anti-Hermitian case. -/
lemma eval_iteratedDeriv_norm_le_skew
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (p : ℕ) (u t : ℝ) :
    ‖iteratedDeriv (p + 1) (fun s : ℝ => P.eval H s) (u * t)‖ ≤
      ((Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) := by
  let B : Fin Υ × Fin Γ → ℝ := fun i ↦ ‖H (P.perm i.1 i.2)‖
  have h := P.eval_iteratedDeriv_norm_le_of_derivProd_le H p (u * t) B (fun _ ↦ 1)
    (fun q _ ↦ by simpa only [mul_one] using norm_derivProd_le_skew P hCoeff H h_skew q u t)
  simpa only [show ∑ i, B i = _ from P.sum_norm_prod H, Finset.prod_const_one, mul_one] using h

/-- Norm bound for the `(p+1)`-st derivative of `s ↦ exp (s • Σ_i H_i)` in the
anti-Hermitian case. -/
lemma norm_iteratedDeriv_exp_sum_le_skew [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸]
    [Nontrivial 𝔸] [StarModule ℝ 𝔸] {ι : Type*} [Fintype ι]
    (H : ι → 𝔸) (p : ℕ) (h_skew_sum : star (∑ i : ι, H i) = -(∑ i : ι, H i)) (s : ℝ) :
    ‖iteratedDeriv (p + 1) (fun r : ℝ => exp (r • ∑ i : ι, H i)) s‖ ≤
      (∑ i : ι, ‖H i‖) ^ (p + 1) := by
  rw [iteratedDeriv_exp_smul_const,
    CStarRing.norm_mul_mem_unitary _ (exp_smul_mem_unitary_of_skewAdjoint h_skew_sum s)]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ H) _)

/-- The `(p+1)`-st derivative of the error is bounded by `(ΥS)^{p+1} + S^{p+1}` in the
anti-Hermitian case, for all `u`, `t`. -/
lemma norm_iteratedDeriv_F_le_skew
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (p : ℕ) (u t : ℝ) :
    ‖iteratedDeriv (p + 1) (fun s : ℝ => P.eval H s - exp (s • ∑ γ : Fin Γ, H γ)) (u * t)‖ ≤
      ((Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) + (∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) :=
  norm_iteratedDeriv_eval_sub_exp_le P H (p + 1) (u * t)
    (eval_iteratedDeriv_norm_le_skew P hCoeff H h_skew p u t)
    (norm_iteratedDeriv_exp_sum_le_skew H p (sum_skewAdjoint H h_skew) (u * t))

/-- `eq:trotter_error_one_norm_scaling_bound` in the anti-Hermitian case: the explicit pointwise
bound, valid for all `t ≥ 0`. -/
theorem trotter_error_bound_one_norm_scaling_of_skew_adjoint
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (p : ℕ) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (h_order : P.IsOrderOf p H) :
    ∀ t : ℝ, 0 ≤ t →
      ‖P.eval H t - exp (t • ∑ γ : Fin Γ, H γ)‖ ≤
        t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) *
          (((Υ : ℝ) * ∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1) +
            (∑ γ : Fin Γ, ‖H γ‖) ^ (p + 1)) := by
  cases ‹NormedAlgebra ℝ 𝔸› using NormedAlgebra.real_induction
  intro t ht
  exact norm_eval_sub_exp_le_of_deriv_bound P H p h_order t ht fun u _ =>
    norm_iteratedDeriv_F_le_skew P hCoeff H h_skew p u t

/-- `lem:trotter_error_one_norm_scaling` (anti-Hermitian branch): the exponential
factor drops out when the `H_γ` are anti-Hermitian. -/
theorem trotter_error_one_norm_scaling_of_skew_adjoint
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (p : ℕ) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (h_order : P.IsOrderOf p H) :
    (fun t : ℝ ↦ ‖P.eval H t - exp (t • ∑ γ : Fin Γ, H γ)‖) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ ((∑ γ : Fin Γ, ‖H γ‖) * t) ^ (p + 1)) := by
  let S : ℝ := ∑ γ : Fin Γ, ‖H γ‖
  let F : ℝ → 𝔸 := fun t => P.eval H t - exp (t • ∑ γ : Fin Γ, H γ)
  let g : ℝ → ℝ := fun t => (S * t) ^ (p + 1)
  let C : ℝ := ((Υ : ℝ) ^ (p + 1) + 1) / (Nat.factorial (p + 1) : ℝ)
  have hge : (fun t => ‖F t‖) =O[𝓝[≥] (0 : ℝ)] g := by
    refine IsBigO.of_bound C ?_
    filter_upwards [show ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 ≤ t from self_mem_nhdsWithin] with t ht
    have hS : 0 ≤ S := Finset.sum_nonneg fun γ _ => norm_nonneg (H γ)
    rw [Real.norm_of_nonneg (norm_nonneg (F t)),
      Real.norm_of_nonneg (show 0 ≤ g t from pow_nonneg (mul_nonneg hS ht) _)]
    have hbound :=
      trotter_error_bound_one_norm_scaling_of_skew_adjoint P hCoeff H p h_skew h_order t ht
    refine hbound.trans_eq ?_
    simp only [C, g, S, mul_pow]
    ring
  have hle : (fun t => ‖F t‖) =O[𝓝[≤] (0 : ℝ)] g :=
    (isBigO_eval_sub_exp_scaled_pow P H p h_order).mono nhdsWithin_le_nhds
  have hsup : 𝓝[≤] (0 : ℝ) ⊔ 𝓝[≥] (0 : ℝ) = 𝓝 (0 : ℝ) := by
    simpa using nhdsWithinLE_sup_nhdsWithinGE (a := (0 : ℝ)) (s := Set.univ)
  simpa only [hsup] using hle.sup hge

end

/-- Telescoping bound: if `‖A‖ ≤ 1` and `‖B‖ ≤ 1`, then `‖A^r − B^r‖ ≤ r · ‖A − B‖`. -/
lemma norm_pow_sub_pow_le_of_norm_le_one
    (A B : 𝔸) (r : ℕ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A ^ r - B ^ r‖ ≤ (r : ℝ) * ‖A - B‖ := by
  simpa only [one_pow, mul_one] using FQFP.norm_pow_sub_pow_le_of_common_bound A B hA hB r

/-- For anti-Hermitian summands, the error after `r > 0` equal steps is at most
`r` times the single-step error. No order condition or restriction on `t` is needed. -/
lemma norm_eval_pow_sub_exp_le_of_skewAdjoint
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (H : Fin Γ → 𝔸) (h_skew : ∀ γ, star (H γ) = -(H γ)) (t : ℝ)
    {r : ℕ} (hr : 0 < r) :
    ‖(P.eval H (t / (r : ℝ))) ^ r - exp (t • ∑ γ, H γ)‖ ≤
      (r : ℝ) * ‖P.eval H (t / (r : ℝ)) - exp ((t / (r : ℝ)) • ∑ γ, H γ)‖ := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [exp_smul_eq_pow_of_div (∑ γ, H γ) t hr]
  exact norm_pow_sub_pow_le_of_norm_le_one _ _ r
    (P.norm_eval_eq_one_of_skewAdjoint H h_skew _).le
    (norm_exp_smul_of_skewAdjoint (sum_skewAdjoint H h_skew) _).le

/-- The real identity `r · (a / r)^(p+1) = a^(p+1) · (r^p)⁻¹`, for `r ≠ 0`. -/
lemma natCast_mul_pow_div_pow_succ (a : ℝ) (r p : ℕ) (hr : (r : ℝ) ≠ 0) :
    (r : ℝ) * (a / (r : ℝ)) ^ (p + 1) = a ^ (p + 1) * ((r : ℝ) ^ p)⁻¹ := by
  rw [div_pow]
  field_simp [hr, pow_ne_zero p hr]
  ring

/-- A single-step bound with exponent `p + 1` yields a repeated-step bound proportional to `r⁻ᵖ`. -/
lemma norm_eval_pow_sub_exp_le_of_step_bound
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (H : Fin Γ → 𝔸) (h_skew : ∀ γ, star (H γ) = -(H γ)) (t : ℝ)
    {r : ℕ} (hr : 0 < r) {p : ℕ} {C : ℝ}
    (hstep : ‖P.eval H (t / r) - exp ((t / r) • ∑ γ, H γ)‖ ≤ C * (t / r) ^ (p + 1)) :
    ‖P.eval H (t / r) ^ r - exp (t • ∑ γ, H γ)‖ ≤ C * t ^ (p + 1) / (r : ℝ) ^ p := by
  calc
    _ ≤ (r : ℝ) * ‖P.eval H (t / r) - exp ((t / r) • ∑ γ, H γ)‖ :=
      norm_eval_pow_sub_exp_le_of_skewAdjoint P H h_skew t hr
    _ ≤ (r : ℝ) * (C * (t / r) ^ (p + 1)) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg r)
    _ = _ := by
      rw [mul_left_comm (r : ℝ) C, natCast_mul_pow_div_pow_succ t r p (by positivity),
        ← mul_assoc, ← div_eq_mul_inv]

/-- For fixed anti-Hermitian summands `H` and fixed `t ≥ 0`, the `r`-step Trotter error
is `O(r^{-p})` as `r → ∞`. This is the fixed-parameter version of
`cor:trotter_number_one_norm_scaling`; the implicit constant may depend on `H` and `t`.
The usual step-count consequence as `ε → 0` additionally requires `p > 0`. -/
theorem trotter_number_one_norm_scaling
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
    [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]
    (hCoeff : P.CoeffAbsLeOne) (H : Fin Γ → 𝔸) (p : ℕ) (h_skew : ∀ γ : Fin Γ, star (H γ) = -(H γ))
    (h_order : P.IsOrderOf p H) (t : ℝ) (ht : 0 ≤ t) :
    (fun r : ℕ => ‖(P.eval H (t / (r : ℝ))) ^ r - exp (t • ∑ γ : Fin Γ, H γ)‖) =O[Filter.atTop]
      (fun r : ℕ => ((r : ℝ) ^ p)⁻¹) := by
  let S := ∑ γ, ‖H γ‖
  let C := (((Υ : ℝ) * S) ^ (p + 1) + S ^ (p + 1)) / (Nat.factorial (p + 1) : ℝ)
  refine IsBigO.of_bound (C * t ^ (p + 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  have hstep := trotter_error_bound_one_norm_scaling_of_skew_adjoint P hCoeff H p h_skew h_order
    (t / r) (div_nonneg ht (Nat.cast_nonneg r))
  have hglobal := norm_eval_pow_sub_exp_le_of_step_bound P H h_skew t hr (C := C) (p := p)
    (hstep.trans_eq (by
      unfold C S
      ring))
  simpa only [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg r) p)), div_eq_mul_inv]
    using hglobal

end TrotterError
