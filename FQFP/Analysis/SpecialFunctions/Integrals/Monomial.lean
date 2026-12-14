/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Monomial integrals

Finite sums of absolute powers and successive interval integrals of monomials admit
explicit formulas.

## Main results

* `TrotterError.integral_sum_mul_pow`.
* `TrotterError.integral_succ_mul_pow_smul`.
* `TrotterError.abs_integral_sum_mul_abs_pow`.
* `TrotterError.iteratedIntegralMonomial`.
* `TrotterError.monomialConstant`.
* `TrotterError.iteratedIntegralMonomial_eq`.
* `TrotterError.monomial_integral_order`.
-/

@[expose] public section

namespace TrotterError

open Asymptotics Finset
open scoped Topology BigOperators

/-- The absolute value of an oriented integral of a nonnegative function is its integral
over the unordered interval. -/
lemma abs_integral_eq_integral_uIoc {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (a b : ℝ) :
    |∫ t in a..b, f t| = ∫ t in Set.uIoc a b, f t :=
  (intervalIntegral.abs_integral_eq_abs_integral_uIoc f).trans
    (abs_of_nonneg (MeasureTheory.integral_nonneg hf))

/-- Integral of an absolute power over the unordered interval between zero and `t`. -/
lemma integral_abs_pow_uIoc (n : ℕ) (t : ℝ) :
    (∫ x in Set.uIoc 0 t, |x| ^ n) = |t| ^ (n + 1) / ((n : ℝ) + 1) := by
  simpa only [sub_zero] using integral_pow_abs_sub_uIoc (a := 0) (b := t) n

/-- Integrating a normalized monomial with a vector coefficient raises its degree by one. -/
lemma integral_succ_mul_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (v : E) (t : ℝ) :
    (∫ x in 0..t, (((n : ℝ) + 1) * x ^ n) • v) = t ^ (n + 1) • v := by
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, mul_div_cancel₀ _ (by positivity)]

/-- Integrating a finite sum of monomials from zero raises each exponent by one. -/
theorem integral_sum_mul_pow {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℝ) (t : ℝ) :
    (∫ x in 0..t, ∑ i ∈ s, c i * x ^ p i) =
      ∑ i ∈ s, c i / ((p i : ℝ) + 1) * t ^ (p i + 1) := by
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦
    ((by fun_prop : Continuous (fun x : ℝ ↦ c i * x ^ p i)).intervalIntegrable 0 t))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero]
  ring

/-- Integrating a finite nonnegative sum of normalized absolute powers raises each exponent by
one. Taking the absolute value accounts for either orientation of the interval. -/
theorem abs_integral_sum_mul_abs_pow {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (t : ℝ) :
    |∫ x in 0..t, ∑ i ∈ s, ((p i : ℝ) + 1) * |x| ^ p i * c i| =
      ∑ i ∈ s, |t| ^ (p i + 1) * c i := by
  rw [abs_integral_eq_integral_uIoc (fun x => Finset.sum_nonneg fun i hi =>
      mul_nonneg (by positivity) (hc i hi)),
    MeasureTheory.integral_finsetSum s fun i _ => by
      have h : Continuous (fun x : ℝ => ((p i : ℝ) + 1) * |x| ^ p i * c i) := by fun_prop
      exact (h.intervalIntegrable 0 t).def']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, integral_abs_pow_uIoc,
    ← mul_div_assoc, mul_comm ((p i : ℝ) + 1), mul_div_cancel_right₀ _ (by positivity)]

/-- The canonical nested iterated integral of a monomial: `Γ` nested integrals, the `(i+1)`-st
integration variable carrying the power `p i`, each integral running from `0` to the immediately
preceding variable (the outermost from `0` to `t`). This is the sequential specialization of the
paper's `lem:monomial`; the general form (each inner upper limit an arbitrary earlier variable)
has the same order `t^{Σp + Γ}` by the same induction. -/
noncomputable def iteratedIntegralMonomial (Γ : ℕ) (p : Fin Γ → ℕ) : ℝ → ℝ :=
  match Γ with
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ τ in 0..t, τ ^ p 0 * iteratedIntegralMonomial n (Fin.tail p) τ

/-- The scalar constant in the closed form of `iteratedIntegralMonomial`: the nested integral of
the monomial equals `monomialConstant Γ p * t ^ ((∑ i, p i) + Γ)`. -/
noncomputable def monomialConstant (Γ : ℕ) (p : Fin Γ → ℕ) : ℝ :=
  match Γ with
  | 0 => 1
  | n + 1 => monomialConstant n (Fin.tail p) / (((∑ i : Fin (n + 1), p i) + (n + 1)) : ℝ)

/-- Closed form of the canonical nested monomial integral. -/
lemma iteratedIntegralMonomial_eq (Γ : ℕ) (p : Fin Γ → ℕ) (t : ℝ) :
    iteratedIntegralMonomial Γ p t = monomialConstant Γ p * t ^ ((∑ i : Fin Γ, p i) + Γ) := by
  induction Γ generalizing t with
  | zero => simp [iteratedIntegralMonomial, monomialConstant]
  | succ n ih =>
      have hsum : (∑ i, p i) = p 0 + ∑ i, Fin.tail p i := Fin.sum_univ_succ p
      simp only [iteratedIntegralMonomial, monomialConstant, ih]
      simp_rw [mul_left_comm (_ ^ p 0), ← pow_add, ← Nat.add_assoc, ← hsum]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [add_assoc, div_mul_eq_mul_div, mul_div_assoc]

/-- `lem:monomial`: the canonical nested iterated integral of a monomial is `O(t^{Σp + Γ})`. -/
theorem monomial_integral_order (Γ : ℕ) (p : Fin Γ → ℕ) :
    (fun t : ℝ => iteratedIntegralMonomial Γ p t) =O[𝓝 (0 : ℝ)]
      (fun t => t ^ ((∑ i : Fin Γ, p i) + Γ)) := by
  simpa only [iteratedIntegralMonomial_eq] using
    isBigO_const_mul_self (monomialConstant Γ p) (fun t : ℝ => t ^ ((∑ i, p i) + Γ)) (𝓝 0)

end TrotterError
