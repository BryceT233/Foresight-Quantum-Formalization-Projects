/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.RingTheory.PowerSeries.Noncommutative.ScalarComposition
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Formal exponential and logarithm over noncommutative rational algebras

The exponential of a series with constant coefficient zero and the logarithm of
a series with constant coefficient one are mutually inverse. The proof uses
scalar composition at one positive element and does not expand words.

## Main results

* `formalExp_formalLog`, `formalLog_formalExp`: the formal inverse identities.
* `coeff_formalExp_congr`, `coeff_formalLog_congr`: preservation of finite prefixes.
* `expListTerm_eq_sum_log_powers`: recovery of product coefficients from the logarithm.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The formal exponential of the positive part of a series. -/
def formalExp (p : PowerSeries A) : PowerSeries A :=
  scalarSeriesApply (exp ℚ) (fun n ↦ coeff n p)

/-- The formal logarithm, evaluated on the positive part of `p - 1`. -/
def formalLog (p : PowerSeries A) : PowerSeries A :=
  scalarSeriesApply (log ℚ) (fun n ↦ coeff n (p - 1))

/-- Subtracting one preserves every positive-degree input to the scalar logarithm. -/
theorem formalLog_eq_scalarSeriesApply (p : PowerSeries A) :
    formalLog p = scalarSeriesApply (log ℚ) (fun n ↦ coeff n p) := by
  ext n
  apply coeff_scalarSeriesApply_congr_right
  intro i hi _
  simp [coeff_one, hi.ne']

@[simp]
theorem constantCoeff_formalLog (p : PowerSeries A) : constantCoeff (formalLog p) = 0 := by
  rw [formalLog, constantCoeff_scalarSeriesApply, constantCoeff_log, map_zero]

@[simp]
theorem constantCoeff_formalExp (p : PowerSeries A) : constantCoeff (formalExp p) = 1 := by
  rw [formalExp, constantCoeff_scalarSeriesApply, constantCoeff_exp, map_one]

/-- Formal exponential inverts formal logarithm at every homogeneous degree. -/
theorem formalExp_formalLog (p : PowerSeries A) (hp : constantCoeff p = 1) :
    formalExp (formalLog p) = p := by
  let u := fun n ↦ coeff n (p - 1)
  have h := scalarSeriesApply_subst (exp ℚ) (log ℚ) (by simp) u
  rw [subst_exp_log] at h
  change scalarSeriesApply (exp ℚ) (fun n ↦ coeff n (scalarSeriesApply (log ℚ) u)) = p
  rw [← h]
  change scalarSeriesApplyHom u (1 + X) = p
  rw [map_add, map_one, scalarSeriesApplyHom_apply, scalarSeriesApply_X,
    positiveSeries_coeff _ (by simp [hp])]
  simp

/-- Formal logarithm inverts formal exponential at every homogeneous degree. -/
theorem formalLog_formalExp (p : PowerSeries A) (hp : constantCoeff p = 0) :
    formalLog (formalExp p) = p := by
  let u := fun n ↦ coeff n p
  have h := scalarSeriesApply_subst (log ℚ) (exp ℚ - 1) (by simp [constantCoeff_exp]) u
  rw [subst_log_exp_sub_one, scalarSeriesApply_X, positiveSeries_coeff p hp] at h
  have hs : scalarSeriesApply (exp ℚ - 1) u = formalExp p - 1 := by
    change scalarSeriesApplyHom u (exp ℚ - 1) = formalExp p - 1
    rw [map_sub, map_one, scalarSeriesApplyHom_apply]
    rfl
  rw [hs] at h
  exact h.symm

/-- The scalar logarithm coefficients are the existing finite logarithm coefficients. -/
theorem coeff_log_eq_logCoeff (n : ℕ) : coeff n (log ℚ) = logCoeff n := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp [coeff_log, logCoeff, hn]

/-- Formal logarithms depend only on the positive coefficients of the input. -/
theorem coeff_formalLog (p : PowerSeries A) (n : ℕ) :
    coeff n (formalLog p) = ∑ k ∈ Finset.range (n + 1),
      logCoeff k • positivePowerCoeff (fun i ↦ coeff i p) k n := by
  simp only [formalLog_eq_scalarSeriesApply, scalarSeriesApply, coeff_mk, coeff_log_eq_logCoeff]

/-- The logarithm of an exponential list has exactly the existing homogeneous coefficients. -/
theorem coeff_formalLog_expListSeries (l : List A) (n : ℕ) :
    coeff n (formalLog (expListSeries l)) = expListLogCoeff l n := by
  simp only [coeff_formalLog, coeff_expListSeries, expListLogCoeff]

/-- Formal exponential coefficients are finite factorial-weighted power coefficients. -/
theorem coeff_formalExp (p : PowerSeries A) (n : ℕ) :
    coeff n (formalExp p) = ∑ k ∈ Finset.range (n + 1),
      (Nat.factorial k : ℚ)⁻¹ • positivePowerCoeff (fun i ↦ coeff i p) k n := by
  simp only [formalExp, scalarSeriesApply, coeff_mk, coeff_exp,
    Algebra.algebraMap_self_apply, one_div]

/-- For a series with zero constant term, its exponential is a finite sum of powers in each
degree. -/
theorem coeff_formalExp_of_constantCoeff_zero {p : PowerSeries A} (hp : constantCoeff p = 0)
    (n : ℕ) : coeff n (formalExp p) = ∑ k ∈ Finset.range (n + 1),
      (Nat.factorial k : ℚ)⁻¹ • coeff n (p ^ k) := by
  simp only [coeff_formalExp, positivePowerCoeff_coeff hp]

/-- Exponentiating the logarithm recovers each ordered product coefficient. -/
theorem expListTerm_eq_sum_log_powers (l : List A) (n : ℕ) :
    expListTerm l n = ∑ k ∈ Finset.range (n + 1),
      (Nat.factorial k : ℚ)⁻¹ • positivePowerCoeff (expListLogCoeff l) k n := by
  rw [← coeff_expListSeries, ← formalExp_formalLog (expListSeries l) (by simp [expListSeries]),
    coeff_formalExp]
  simp only [coeff_formalLog_expListSeries]

/-- A degree of the product can be recovered from any matching positive logarithm prefix. -/
theorem expListTerm_eq_sum_log_powers_of_eq (l : List A) (n : ℕ) (u : ℕ → A)
    (h : ∀ i, 0 < i → i ≤ n → expListLogCoeff l i = u i) :
    expListTerm l n = ∑ k ∈ Finset.range (n + 1),
      (Nat.factorial k : ℚ)⁻¹ • positivePowerCoeff u k n := by
  rw [expListTerm_eq_sum_log_powers]
  simp only [positivePowerCoeff_congr _ _ n h]

/-- The formal logarithm of one is zero. -/
@[simp]
theorem formalLog_one : formalLog (1 : PowerSeries A) = 0 := by
  ext n
  rw [← expListSeries_nil, coeff_formalLog_expListSeries]
  simp

/-- Equality of positive prefixes is preserved by formal logarithms. -/
theorem coeff_formalLog_congr (p q : PowerSeries A) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → coeff i p = coeff i q) :
    coeff n (formalLog p) = coeff n (formalLog q) := by
  simpa only [formalLog_eq_scalarSeriesApply] using
    coeff_scalarSeriesApply_congr_right (log ℚ) _ _ n h

/-- The product's logarithm in degree `n` depends only on its positive coefficients up to `n`. -/
theorem expListLogCoeff_congr (l r : List A) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → expListTerm l i = expListTerm r i) :
    expListLogCoeff l n = expListLogCoeff r n := by
  simpa only [coeff_formalLog_expListSeries] using
    coeff_formalLog_congr (expListSeries l) (expListSeries r) n fun i hi hin ↦ by
      simpa only [coeff_expListSeries] using h i hi hin

/-- Equality of positive prefixes is preserved by formal exponentials. -/
theorem coeff_formalExp_congr (p q : PowerSeries A) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → coeff i p = coeff i q) :
    coeff n (formalExp p) = coeff n (formalExp q) :=
  coeff_scalarSeriesApply_congr_right (exp ℚ) _ _ n h

/-- Exponentiating a matching positive logarithm prefix recovers the original coefficient. -/
theorem coeff_formalExp_eq_of_log_eq (p q : PowerSeries A) (n : ℕ) (hq : constantCoeff q = 1)
    (h : ∀ i, 0 < i → i ≤ n → coeff i p = coeff i (formalLog q)) :
    coeff n (formalExp p) = coeff n q := by
  simpa only [formalExp_formalLog q hq] using coeff_formalExp_congr p (formalLog q) n h

/-- Exponentiating a matching positive logarithm prefix recovers the ordered product coefficient. -/
theorem coeff_formalExp_eq_expListTerm_of_log_eq (p : PowerSeries A) (l : List A) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → coeff i p = expListLogCoeff l i) :
    coeff n (formalExp p) = expListTerm l n := by
  simpa only [coeff_expListSeries] using
    coeff_formalExp_eq_of_log_eq p (expListSeries l) n (by simp [expListSeries]) fun i hi hin ↦ by
      simpa only [coeff_formalLog_expListSeries] using h i hi hin

end FQFP
