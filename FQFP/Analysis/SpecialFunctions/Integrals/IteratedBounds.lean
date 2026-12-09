/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.RealScalar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval-integral identities and bounds

Ordinary interval integrals used in Dyson-series, Taylor remainder and Trotter
error estimates. The interval integral carries the orientation of its endpoints.

## Main results

* `integral_mul_integral_pow_div_factorial`: the iterated-integral FTC identity.
* `abs_integral_mul_abs_integral_pow_div_factorial`: its two-sided norm companion.
* `integral_abs_sub_pow_uIoc`: the beta integral used in commutator estimates.
* `norm_intervalIntegral_le_of_le_abs_sub_pow`: a pointwise power bound for either time direction.
* `integral_smul_eq_integral_mul_sub`: the substituted Taylor remainder integral.
* `norm_intervalIntegral_le_const_mul_abs_pow_div_factorial_mul`: integrate a
  factorial-polynomial norm bound.
-/

@[expose] public section

open scoped RealScalar

namespace TrotterError

open NormedSpace
open scoped Topology BigOperators Interval

/-- Integrate a product of two finite linear combinations by integrating each pair of factors. -/
lemma _root_.intervalIntegral.integral_sum_smul_mul_sum_smul
    {𝕜 A ι κ : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    [NormedSpace ℝ A] [SMulCommClass ℝ 𝕜 A] [Fintype ι] [Fintype κ] {a b : ℝ}
    (c : ι → 𝕜) (d : κ → 𝕜) {f : ι → ℝ → A} {g : κ → ℝ → A}
    (h : ∀ i j, Continuous fun t => f i t * g j t) :
    (∫ t in a..b, (∑ i, c i • f i t) * (∑ j, d j • g j t)) =
      ∑ p : ι × κ, (c p.1 * d p.2) • ∫ t in a..b, f p.1 t * g p.2 t := by
  simp_rw [Fintype.sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ← Fintype.sum_prod_type']
  rw [intervalIntegral.integral_finsetSum fun p _ =>
    ((h p.1 p.2).const_smul (c p.1 * d p.2)).intervalIntegrable a b]
  simp only [intervalIntegral.integral_smul]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-! ### The fundamental-theorem identity behind the norm bound -/

private lemma hasDerivAt_integral_right {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ u in a..x, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- For continuous `f`, the iterated-integral identity
`∫ τ in a..b, f τ * (∫ u in a..τ, f u)^n / n! = (∫ u in a..b, f u)^(n+1) / (n+1)!`
(valid for all `a b`, with the interval integral carrying the orientation).
Substitution by the primitive of `f` reduces the integral to that of a monomial.
This identity gives the factorial in the Dyson-term bound `(∫ ‖H‖)^n/n!`. -/
lemma integral_mul_integral_pow_div_factorial (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (n : ℕ) :
    (∫ τ in a..b, f τ * (∫ u in a..τ, f u) ^ n / Nat.factorial n) =
      (∫ u in a..b, f u) ^ (n + 1) / Nat.factorial (n + 1) := by
  have h := intervalIntegral.integral_deriv_smul_comp (a := a) (b := b)
    (fun t _ => hasDerivAt_integral_right hf a t) hf.continuousOn (continuous_id.pow n)
  rw [intervalIntegral.integral_div]
  simpa [Function.comp_def, smul_eq_mul, integral_pow, Nat.factorial_succ, div_div] using
    congrArg (· / (n.factorial : ℝ)) h

/-- For continuous nonnegative `g`, the "distance travelled" `|∫_t₁^x g|` is bounded on any
interval `[a, b]` by the sum of its endpoint values: monotonicity of the oriented integral. -/
lemma abs_integral_le_abs_integral_of_mem_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (hgnn : ∀ t, 0 ≤ g t) (t₁ a b x : ℝ) (hx : x ∈ Set.Icc a b) :
    |(∫ u in t₁..x, g u)| ≤ |(∫ u in t₁..a, g u)| + |(∫ u in t₁..b, g u)| := by
  have hmono := monotone_of_hasDerivAt_nonneg (hasDerivAt_integral_right hg t₁) hgnn
  exact (abs_le_max_abs_abs (hmono hx.1) (hmono hx.2)).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

/-- `∫ τ in a..b, (τ - a)^n = (b - a)^(n+1) / (n+1)`. -/
lemma integral_sub_pow (a b : ℝ) (n : ℕ) :
    (∫ τ in a..b, (τ - a) ^ n) = (b - a) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x ^ n) a, sub_self, integral_pow]
  simp

/-- Left multiplication by a constant commutes with the interval integral (for a general normed
ℝ-algebra). -/
lemma integral_mul_left (c : 𝔸) (f : ℝ → 𝔸) (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, c * f x) = c * ∫ x in a..b, f x := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.mul ℝ 𝔸 c).intervalIntegral_comp_comm (hf.intervalIntegrable a b)

/-- For a nonnegative integrand, the unordered interval gives the absolute value of the
oriented integral. -/
private lemma abs_integral_eq_integral_uIoc {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (a b : ℝ) :
    |∫ t in a..b, f t| = ∫ t in Set.uIoc a b, f t :=
  (intervalIntegral.abs_integral_eq_abs_integral_uIoc f).trans
    (abs_of_nonneg (MeasureTheory.integral_nonneg hf))

/-- For nonnegative continuous `f, g` and `x` in the unordered interval between `a` and `b`, the
sum of the two partial oriented-absolute integrals `|∫_x^b f| + |∫_a^x g|` is at most
`|∫_a^b (f + g)|`. Each nonnegative integrand can be integrated over the whole interval. -/
lemma abs_integral_add_le_abs_integral_of_mem_uIcc {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfnn : ∀ t, 0 ≤ f t) (hgnn : ∀ t, 0 ≤ g t) (a b x : ℝ)
    (hx : x ∈ Set.uIcc a b) :
    |∫ u in x..b, f u| + |∫ u in a..x, g u| ≤ |∫ u in a..b, f u + g u| := by
  rw [abs_integral_eq_integral_uIoc hfnn, abs_integral_eq_integral_uIoc hgnn,
    abs_integral_eq_integral_uIoc (fun u => add_nonneg (hfnn u) (hgnn u)),
    MeasureTheory.integral_add (hf.intervalIntegrable a b).def' (hg.intervalIntegrable a b).def']
  have mono {h : ℝ → ℝ} (hh : Continuous h) (hn : ∀ t, 0 ≤ h t) {c d : ℝ}
      (hsub : Set.uIcc c d ⊆ Set.uIcc a b) :
      (∫ u in Set.uIoc c d, h u) ≤ ∫ u in Set.uIoc a b, h u :=
    MeasureTheory.setIntegral_mono_set (hh.intervalIntegrable a b).def'
      (Filter.Eventually.of_forall hn)
      (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub).eventuallySubset
  exact add_le_add (mono hf hfnn (Set.uIcc_subset_uIcc_right hx))
    (mono hg hgnn (Set.uIcc_subset_uIcc_left hx))

end TrotterError

namespace TrotterError

open NormedSpace MeasureTheory
open scoped algebraMap

/-- The beta-type integral `∫ u in uIoc 0 τ, |τ - u|^(q-1) du = |τ|^q / q`, for `1 ≤ q`. -/
lemma integral_abs_sub_pow_uIoc (q : ℕ) (τ : ℝ) (hq : 1 ≤ q) :
    (∫ u in Set.uIoc (0 : ℝ) τ, |τ - u| ^ (q - 1)) = |τ| ^ q / (q : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : q ≠ 0)
  rw [Set.uIoc_comm]
  simpa only [Nat.add_one_sub_one, abs_sub_comm τ, zero_sub, abs_neg, Nat.cast_succ] using
    integral_pow_abs_sub_uIoc (a := τ) (b := 0) n

/-- A pointwise power bound centered at the terminal endpoint bounds the integral for either
orientation of the interval. -/
lemma norm_intervalIntegral_le_of_le_abs_sub_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) {C τ : ℝ} {q : ℕ} (hC : 0 ≤ C) (hq : 1 ≤ q)
    (h : ∀ u ∈ Set.uIoc (0 : ℝ) τ, ‖f u‖ ≤ C * |τ - u| ^ (q - 1)) :
    ‖∫ u in 0..τ, f u‖ ≤ C * (|τ| ^ q / q) := by
  calc
    _ ≤ |∫ u in 0..τ, C * |τ - u| ^ (q - 1)| := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le
      · rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with u hu
        exact h u hu
      · exact (by fun_prop : Continuous fun u : ℝ ↦ C * |τ - u| ^ (q - 1)).intervalIntegrable 0 τ
    _ = _ := by
      rw [abs_integral_eq_integral_uIoc (f := fun u => C * |τ - u| ^ (q - 1))
        (fun _ => by positivity), integral_const_mul, integral_abs_sub_pow_uIoc q τ hq]

/-- `∫₀^τ |s|^(p-1)/(p-1)! ds = |τ|^p/p!` over the unordered interval, for `1 ≤ p`. -/
lemma integral_abs_pow_sub_div_factorial_uIoc (p : ℕ) (τ : ℝ) (hp : 1 ≤ p) :
    (∫ s in Set.uIoc (0 : ℝ) τ, |s| ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) =
      |τ| ^ p / (Nat.factorial p : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : p ≠ 0)
  have hpow := integral_pow_abs_sub_uIoc (a := 0) (b := τ) n
  simp only [sub_zero] at hpow
  rw [Nat.add_one_sub_one, integral_div, hpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_div]

/-- `|∫₀^τ |s|^(p-1)/(p-1)! ds| = |τ|^p/p!` for `1 ≤ p`. -/
lemma abs_integral_abs_pow_div_factorial (p : ℕ) (τ : ℝ) (hp : 1 ≤ p) :
    |∫ s in 0..τ, |s| ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)|
      = |τ| ^ p / (Nat.factorial p : ℝ) := by
  rw [abs_integral_eq_integral_uIoc (f := fun s => |s| ^ (p - 1) / (Nat.factorial (p - 1) : ℝ))
    (fun _ => by positivity), integral_abs_pow_sub_div_factorial_uIoc p τ hp]

/-- For continuous nonnegative `g`, the two-sided FTC identity
`|∫ τ in a..b, g τ * |∫ u in a..τ, g u|^n / n!| = |∫ u in a..b, g u|^(n+1) / (n+1)!`.
This is the "backward" companion of `integral_mul_integral_pow_div_factorial`. -/
lemma abs_integral_mul_abs_integral_pow_div_factorial (g : ℝ → ℝ) (hg : Continuous g)
    (hgnn : ∀ τ, 0 ≤ g τ) (a b : ℝ) (n : ℕ) :
    |∫ τ in a..b, g τ * |∫ u in a..τ, g u| ^ n / Nat.factorial n| =
      |∫ u in a..b, g u| ^ (n + 1) / Nat.factorial (n + 1) := by
  let F := fun t => ∫ u in a..t, g u
  have hF : ∀ t, HasDerivAt F (g t) t := hasDerivAt_integral_right hg a
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := a) (b := b)
    (g := fun x : ℝ => |x| ^ n / n.factorial)
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => hF t) (fun t _ => hgnn t)
  calc
    _ = |∫ x in 0..F b, |x| ^ n / n.factorial| := by
      simpa only [smul_eq_mul, Function.comp_apply, ← mul_div_assoc, F,
        intervalIntegral.integral_same] using congrArg abs h
    _ = _ := by
      simpa only [Nat.add_one_sub_one] using abs_integral_abs_pow_div_factorial (n + 1) (F b)
        (by lia)

/-- The standard Taylor remainder integral equals the paper's substituted form:
`∫₀^τ (τ-s)^n/n! • F s = ∫₀^τ F (τ-s) * (s^n/n!)`. -/
lemma integral_smul_eq_integral_mul_sub {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (F : ℝ → 𝔸) (n : ℕ) (τ : ℝ) :
    (∫ s in 0..τ, ((τ - s) ^ n / (Nat.factorial n : ℝ)) • F s) =
      ∫ s in 0..τ, F (τ - s) * ((s ^ n / (Nat.factorial n : ℝ)) : 𝔸) := by
  calc
    (∫ s in 0..τ, ((τ - s) ^ n / (Nat.factorial n : ℝ)) • F s)
        = ∫ s in 0..τ, F s * (((τ - s) ^ n / (Nat.factorial n : ℝ)) : 𝔸) := by
            apply intervalIntegral.integral_congr_uIoo
            intro s hs
            dsimp only
            rw [Algebra.smul_def, Algebra.commutes]
    _ = ∫ s in 0..τ, F (τ - s) * ((s ^ n / (Nat.factorial n : ℝ)) : 𝔸) := by
            simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := τ) (d := τ)
              (f := fun u => F (τ - u) * ((u ^ n / (Nat.factorial n : ℝ)) : 𝔸)))

/-- `∫₀¹ (1-u)^p du = 1/(p+1)`. -/
lemma intervalIntegral_one_sub_pow (p : ℕ) :
    (∫ u in (0 : ℝ)..(1 : ℝ), (1 - u) ^ p) = (1 : ℝ) / ((p + 1 : ℕ) : ℝ) := by
  calc
    (∫ u in (0 : ℝ)..(1 : ℝ), (1 - u) ^ p)
        = ∫ u in (0 : ℝ)..(1 : ℝ), u ^ p := by
            simpa using (intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ p)
              (a := 0) (b := 1) (d := 1))
    _ = (1 : ℝ) / ((p + 1 : ℕ) : ℝ) := by
        have hp : (p + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero p
        rw [integral_pow, one_pow, zero_pow hp]
        simp

/-- `∫₀ᵗ C · |τ|^p / p! dτ = (C / p!) · t^{p+1}/(p+1)`, for `t ≥ 0`. -/
lemma intervalIntegral_const_mul_abs_pow_div_factorial (C : ℝ) (p : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ τ in 0..t, C * |τ| ^ p / (Nat.factorial p : ℝ) =
      (C / (Nat.factorial p : ℝ)) * (t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by
  calc
    ∫ τ in 0..t, C * |τ| ^ p / (Nat.factorial p : ℝ)
        = ∫ τ in 0..t, (C / (Nat.factorial p : ℝ)) * |τ| ^ p := by
            apply intervalIntegral.integral_congr_uIoo
            intro τ _
            ring
    _ = (C / (Nat.factorial p : ℝ)) * ∫ τ in 0..t, |τ| ^ p := by
            rw [intervalIntegral.integral_const_mul]
    _ = (C / (Nat.factorial p : ℝ)) * ∫ τ in 0..t, τ ^ p := by
            congr 1
            apply intervalIntegral.integral_congr_uIoo
            intro τ hτ
            have hτ_pos : 0 < τ := by simpa [Set.uIoo, min_eq_left ht] using hτ.1
            simp [abs_of_nonneg hτ_pos.le]
    _ = (C / (Nat.factorial p : ℝ)) * (t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by simp

/-- `∫₀ᵗ (C · |τ|^p / p!) · E dτ = (C / p!) · E · t^{p+1}/(p+1)`, for `t ≥ 0` and any constant
`E`. -/
lemma intervalIntegral_const_mul_abs_pow_div_factorial_mul (C E : ℝ) (p : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ τ in 0..t, C * |τ| ^ p / (Nat.factorial p : ℝ) * E =
      (C / (Nat.factorial p : ℝ)) * E * (t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by
  calc
    ∫ τ in 0..t, C * |τ| ^ p / (Nat.factorial p : ℝ) * E
        = (∫ τ in 0..t, C * |τ| ^ p / (Nat.factorial p : ℝ)) * E := by
            rw [intervalIntegral.integral_mul_const]
    _ = (C / (Nat.factorial p : ℝ)) * (t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) * E := by
            rw [intervalIntegral_const_mul_abs_pow_div_factorial C p t ht]
    _ = (C / (Nat.factorial p : ℝ)) * E * (t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by ring

/-- Integrating a factorial-polynomial majorant with a constant multiplier gives a norm
bound in any real normed space. The scalar majorant is continuous; no continuity or
interval-integrability hypothesis on `f` is required. -/
lemma norm_intervalIntegral_le_const_mul_abs_pow_div_factorial_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (C M : ℝ) (p : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hpoint : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      ‖f τ‖ ≤ C * |τ| ^ p / (Nat.factorial p : ℝ) * M) :
    ‖∫ τ in 0..t, f τ‖ ≤
      (C / (Nat.factorial p : ℝ)) * M * (t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by
  calc
    ‖∫ τ in 0..t, f τ‖ ≤ ∫ τ in 0..t, C * |τ| ^ p / (Nat.factorial p : ℝ) * M :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (by
          filter_upwards with τ hτ
          exact hpoint τ hτ)
        ((by fun_prop : Continuous fun τ : ℝ =>
          C * |τ| ^ p / (Nat.factorial p : ℝ) * M).intervalIntegrable 0 t)
    _ = _ := intervalIntegral_const_mul_abs_pow_div_factorial_mul C M p t ht

end TrotterError
