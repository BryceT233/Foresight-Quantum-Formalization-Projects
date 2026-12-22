/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import FQFP.Analysis.Asymptotics.Pow

/-!
# Taylor vanishing orders and integral remainders

Real normed-space functions have equivalent smooth vanishing-order and power bounds.

## Main results

* `TrotterError.taylorWithinEval_eq_smul_of_iteratedDeriv_eq_zero_below`.
* `TrotterError.isLittleO_sub_pow_smul_of_iteratedDeriv`.
* `TrotterError.tendsto_inv_pow_smul_of_isLittleO`.
* `TrotterError.isBigO_norm_iff_iteratedDeriv_eq_zero`.
* `TrotterError.taylorWithinEval_eq_zero_of_iteratedDeriv_eq_zero`.
* `TrotterError.taylor_paper_scalar_eq`.
* `TrotterError.taylor_integral_remainder_iteratedDeriv`.
* `TrotterError.taylor_integral_remainder_iteratedDeriv_zero`.
* `TrotterError.taylor_integral_remainder_iteratedDeriv_zero_paper`.
-/

@[expose] public section

namespace TrotterError

open NormedSpace Asymptotics Finset Filter
open scoped Topology BigOperators ContDiff algebraMap

/-- If the first `n` iterated derivatives of `F` at `x₀` vanish, then the `n`-th Taylor
polynomial of `F` at `x₀` is just the leading term `(x - x₀)^n • ((n! : ℝ)⁻¹ • F⁽ⁿ⁾(x₀))`. -/
lemma taylorWithinEval_eq_smul_of_iteratedDeriv_eq_zero_below
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (n : ℕ) {x₀ x : ℝ}
    (h0 : ∀ k < n, iteratedDeriv k F x₀ = 0) :
    taylorWithinEval F n Set.univ x₀ x =
      (x - x₀) ^ n • ((Nat.factorial n : ℝ)⁻¹ • iteratedDeriv n F x₀) := by
  rw [taylor_within_apply, Finset.sum_range_succ]
  have hsum : (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k) •
      iteratedDerivWithin k F Set.univ x₀) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [iteratedDerivWithin_univ, h0 k hkn, smul_zero]
  rw [hsum, zero_add]
  simp only [iteratedDerivWithin_univ]
  rw [mul_smul, smul_comm]

/-- A curve whose lower derivatives vanish has its prescribed leading Taylor
term, with a little-o remainder of the same order. -/
theorem isLittleO_sub_pow_smul_of_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (n : ℕ) (L : E)
    (hF : ContDiff ℝ n F) (hzero : ∀ k < n, iteratedDeriv k F 0 = 0)
    (hlead : iteratedDeriv n F 0 = (Nat.factorial n : ℝ) • L) :
    (fun t ↦ F t - t ^ n • L) =o[𝓝 (0 : ℝ)] (fun t ↦ t ^ n) := by
  have htaylor := taylor_isLittleO_univ (x₀ := 0) hF
  refine htaylor.congr_left (fun t ↦ ?_) |>.congr_right (fun t ↦ by simp)
  rw [taylorWithinEval_eq_smul_of_iteratedDeriv_eq_zero_below F n hzero, hlead]
  simp [smul_smul, show (Nat.factorial n : ℝ) ≠ 0 by positivity]

/-- A leading power asymptotic gives the normalized vector limit on the
punctured neighborhood, without requiring a nonzero leading coefficient. -/
theorem tendsto_inv_pow_smul_of_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {n : ℕ} {L : E}
    (hF : (fun t ↦ F t - t ^ n • L) =o[𝓝 (0 : ℝ)] (fun t ↦ t ^ n)) :
    Tendsto (fun t ↦ (t ^ n)⁻¹ • F t) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  apply FQFP.tendsto_inv_smul_of_isLittleO_sub _ (hF.mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact pow_ne_zero n ht

/-- A smooth function `F` satisfies `‖F t‖ = O(t^(p + 1))` as `t → 0` if and only if its
iterated derivatives of orders zero through `p` vanish at `0` (CS19, Supplementary Lemma 1). -/
theorem isBigO_norm_iff_iteratedDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (p : ℕ) (hF : ContDiff ℝ ∞ F) :
    (fun t : ℝ => ‖F t‖) =O[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ (p + 1)) ↔
      ∀ j : ℕ, j ≤ p → iteratedDeriv j F 0 = 0 := by
  have remainder (n : ℕ) (hzero : ∀ k < n, iteratedDeriv k F 0 = 0) :=
    isLittleO_sub_pow_smul_of_iteratedDeriv F n ((n.factorial : ℝ)⁻¹ • iteratedDeriv n F 0)
      (contDiff_infty.mp hF n) hzero (by simp [smul_smul, Nat.factorial_ne_zero])
  rw [isBigO_norm_left]
  constructor
  · intro hbig j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hlead := tendsto_inv_pow_smul_of_isLittleO (remainder j fun k hk => ih k hk (by lia))
      have hsmall := hbig.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_of_le hj))
      have hzero := tendsto_nhds_unique hlead
        (hsmall.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds)
      simpa [Nat.factorial_ne_zero] using hzero
  · intro hzero
    apply (remainder (p + 1) fun k hk => hzero k (Nat.lt_succ_iff.mp hk)).isBigO.congr_of_sub.mpr
    exact isBigO_of_le' _ fun t => by rw [norm_smul, mul_comm]

/-- If the iterated derivatives of `f` of orders zero through `p` vanish at `0`, its Taylor
polynomial on `uIcc 0 t` (with base point `0`) vanishes, provided `t ≠ 0`. -/
lemma taylorWithinEval_eq_zero_of_iteratedDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : ℕ} {t : ℝ}
    (hf : ContDiff ℝ (p + 1) f)
    (h0 : ∀ k ≤ p, iteratedDeriv k f 0 = 0)
    (ht : t ≠ 0) :
    taylorWithinEval f p (Set.uIcc 0 t) 0 t = 0 := by
  rw [taylor_within_apply]
  have hud : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) t) := uniqueDiffOn_uIcc (Ne.symm ht)
  apply Finset.sum_eq_zero
  intro k hk
  have hk_le_p : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_le : k ≤ p + 1 := le_trans hk_le_p (Nat.le_succ p)
  rw [iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (mod_cast hk_le))
    (by simp)]
  simp [h0 k hk_le_p]

/-- The scalar identity used to pass from the standard integral remainder to the paper's
substituted form: `t * (t - u * t)^p / p! = (p + 1) * (1 - u)^p * t^(p + 1) / (p + 1)!`. -/
lemma taylor_paper_scalar_eq (p : ℕ) (t u : ℝ) :
    t * ((t - u * t) ^ p / (Nat.factorial p : ℝ)) =
      (p + 1 : ℝ) * ((1 - u) ^ p * (t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ))) := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp
  rw [mul_pow]
  push_cast
  ring

/-- Taylor's integral remainder for a smooth curve, using ordinary derivatives throughout.
The oriented formula also holds when the endpoints coincide. -/
theorem taylor_integral_remainder_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (a b : ℝ) :
    f b - ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹ * (b - a) ^ k) • iteratedDeriv k f a =
      ∫ s in a..b, ((b - s) ^ n / (n.factorial : ℝ)) • iteratedDeriv (n + 1) f s := by
  rcases eq_or_ne a b with rfl | hab
  · simp [zero_pow_eq, Finset.sum_ite_eq']
  have hu := uniqueDiffOn_uIcc hab
  have he (k : ℕ) (hk : k ≤ n + 1) {s : ℝ} (hs : s ∈ Set.uIcc a b) :
      iteratedDerivWithin k f (Set.uIcc a b) s = iteratedDeriv k f s :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (mod_cast hk)) hs
  have ht := taylor_integral_remainder (x₀ := a) (x := b) (n := n) hf.contDiffOn
  rw [taylor_within_apply] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · congr 1
    exact sum_congr rfl fun k hk =>
      congrArg (_ • ·) (he k (mem_range.mp hk).le Set.left_mem_uIcc).symm
  · exact intervalIntegral.integral_congr fun s hs => congrArg (_ • ·) (he _ le_rfl hs)

/-- Taylor's theorem with integral remainder when the derivatives of orders zero through `p`
vanish at `0`: `f t = ∫₀ᵗ ((t - s)^p / p!) • f⁽ᵖ⁺¹⁾(s) ds`. -/
theorem taylor_integral_remainder_iteratedDeriv_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {p : ℕ} {t : ℝ}
    (hf : ContDiff ℝ (p + 1) f)
    (h0 : ∀ k ≤ p, iteratedDeriv k f 0 = 0) :
    f t = ∫ s in (0 : ℝ)..t,
      ((t - s) ^ p / (Nat.factorial p : ℝ)) • iteratedDeriv (p + 1) f s := by
  rw [← taylor_integral_remainder_iteratedDeriv hf 0 t]
  exact (sub_eq_self.mpr (sum_eq_zero fun k hk => by
    rw [h0 k (Nat.lt_succ_iff.mp (mem_range.mp hk)), smul_zero])).symm

/-- Taylor's theorem with the integral remainder in the paper's substituted form
(`s = u * t`): `f t = (p + 1) • ∫₀¹ (1 - u)^p * t^(p + 1) / (p + 1)! • f⁽ᵖ⁺¹⁾(u * t) du`. -/
theorem taylor_integral_remainder_iteratedDeriv_zero_paper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {p : ℕ} {t : ℝ}
    (hf : ContDiff ℝ (p + 1) f)
    (h0 : ∀ k ≤ p, iteratedDeriv k f 0 = 0) :
    f t = (p + 1 : ℝ) • ∫ u in (0 : ℝ)..(1 : ℝ),
      ((1 - u) ^ p * (t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ))) •
        iteratedDeriv (p + 1) f (u * t) := by
  rw [taylor_integral_remainder_iteratedDeriv_zero hf h0]
  calc
    ∫ s in (0 : ℝ)..t, ((t - s) ^ p / (Nat.factorial p : ℝ)) • iteratedDeriv (p + 1) f s
        = t • ∫ u in (0 : ℝ)..(1 : ℝ),
            ((t - u * t) ^ p / (Nat.factorial p : ℝ)) • iteratedDeriv (p + 1) f (u * t) := by
            simpa [mul_zero, one_mul] using
              (intervalIntegral.smul_integral_comp_mul_right
                (f := fun s => ((t - s) ^ p / (Nat.factorial p : ℝ)) • iteratedDeriv (p + 1) f s)
                (a := 0) (b := 1) (c := t)).symm
    _ = (p + 1 : ℝ) • ∫ u in (0 : ℝ)..(1 : ℝ),
          ((1 - u) ^ p * (t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ))) •
            iteratedDeriv (p + 1) f (u * t) := by
          simp only [← intervalIntegral.integral_smul]
          apply intervalIntegral.integral_congr_uIoo
          intro u _
          simp only [smul_smul]
          exact congrArg₂ (fun r y => r • y) (taylor_paper_scalar_eq p t u) rfl

end TrotterError
