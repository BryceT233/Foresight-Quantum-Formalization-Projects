/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.DefectSeries
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Conjugation.Coefficients

/-!
# Formal coefficients of ordered conjugations

The multinomial conjugation coefficients agree with coefficients of the
corresponding formal exponential products. Low coefficients can consequently
be read directly from the jet of a transport and its formal inverse.

## Main results

* `coeff_expListSeries_conjugate`: formal and multinomial conjugation coefficients agree.
* `coeff_expListSeries_reverse_two_of_one_eq_zero`: reversal negates the quadratic term.
* `coeff_conjugate_of_one_eq_zero`: through degree three, each positive term is a single bracket.
* `conjCoeff_reverse_get_of_one_eq_zero`: the same formula for an ordered exponential list.
* `coeff_expListSeries_mul_reverse_add_two`: the first correction to a transported series.
-/

@[expose] public noncomputable section

open Finset PowerSeries

namespace FQFP

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra ℝ A]

/-- Formal ordered conjugations have exactly the multinomial coefficients. -/
theorem coeff_expListSeries_conjugate {s : ℕ} (Z : Fin s → A) (B : A) (n : ℕ) :
    coeff n (expListSeries (List.ofFn Z).reverse * C B *
      expListSeries ((List.ofFn Z).map Neg.neg)) = TrotterError.conjCoeff Z B n := by
  induction s generalizing n with
  | zero =>
      by_cases hn : n = 0
      · subst n
        simp [TrotterError.conjCoeff_zero, expListSeries_nil]
      · simp [TrotterError.conjCoeff_empty, hn, expListSeries_nil, coeff_C]
  | succ s ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      simp only [List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, expListSeries_append,
        expListSeries_cons_eq_exponentialCurve, expListSeries_nil, mul_one]
      rw [mul_assoc (exponentialCurve _) _ (C B), ← mul_assoc _ _ (exponentialCurve _),
        mul_assoc (exponentialCurve _), coeff_exponentialCurve_conjugate,
        TrotterError.conjCoeff_succ]
      simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast,
        ad_rat_pow_eq_adPow, ih]

omit [Algebra ℝ A] in
/-- Reversing a zero-linear exponential list negates its quadratic coefficient. -/
theorem coeff_expListSeries_reverse_two_of_one_eq_zero (l : List A)
    (h1 : coeff 1 (expListSeries l) = 0) :
    coeff 2 (expListSeries l.reverse) = -coeff 2 (expListSeries l) := by
  have h2 : expListTerm (l.map Neg.neg) 2 = expListTerm l 2 := by
    simpa using expListTerm_smul l (-1 : ℚ) 2
  rw [coeff_expListSeries, expListTerm_one] at h1
  have h := congrArg (coeff 2) (expListSeries_mul_reverse_neg l.reverse)
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, coeff_expListSeries, expListTerm_one, h1, h2] at h
  simpa only [coeff_expListSeries] using eq_neg_of_add_eq_zero_right h

section

variable {A : Type*} [Ring A]

/-- Through degree three, conjugation by a series with vanishing linear term acts
by the bracket with the corresponding coefficient. -/
theorem coeff_conjugate_of_one_eq_zero (U V : PowerSeries A) (B : A)
    (hUV : U * V = 1) (hU0 : coeff 0 U = 1) (hV0 : coeff 0 V = 1)
    (hU1 : coeff 1 U = 0) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3) :
    coeff n (U * C B * V) = ⁅coeff n U, B⁆ := by
  have hV1 := congrArg (coeff 1) hUV
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, hU0, hU1] at hV1
  have hcomm : (U * C B - C B * U) * V = U * C B * V - C B := by
    rw [sub_mul, mul_assoc (C B), hUV, mul_one]
  have h := congrArg (coeff n) hcomm
  rw [map_sub, coeff_C_of_ne_zero hn.ne', sub_zero] at h
  rw [← h, coeff_mul, sum_eq_single_of_mem (n, 0) (mem_antidiagonal.mpr (Nat.add_zero n))]
  · simp [hV0, Ring.lie_def]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = n := mem_antidiagonal.mp hij
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext hsum rfl)
    rw [coeff_zero_eq_constantCoeff_apply] at hU0
    rcases show i = 0 ∨ i = 1 ∨ j = 1 by lia with h | h | h <;> simp [h, hU0, hU1, hV1]

/-- A transport with no linear term conjugates quadratically by its quadratic coefficient. -/
theorem coeff_conjugate_two_of_one_eq_zero (U V : PowerSeries A) (B : A)
    (hUV : U * V = 1) (hU0 : coeff 0 U = 1) (hV0 : coeff 0 V = 1)
    (hU1 : coeff 1 U = 0) :
    coeff 2 (U * C B * V) = ⁅coeff 2 U, B⁆ :=
  coeff_conjugate_of_one_eq_zero U V B hUV hU0 hV0 hU1 (by decide) (by decide)

/-- Vanishing linear and cubic transport coefficients also cancel the cubic conjugation. -/
theorem coeff_conjugate_three_of_one_eq_zero_of_three_eq_zero
    (U V : PowerSeries A) (B : A) (hUV : U * V = 1)
    (hU0 : coeff 0 U = 1) (hV0 : coeff 0 V = 1)
    (hU1 : coeff 1 U = 0) (hU3 : coeff 3 U = 0) :
    coeff 3 (U * C B * V) = 0 := by
  rw [coeff_conjugate_of_one_eq_zero U V B hUV hU0 hV0 hU1 (by decide) (by decide), hU3]
  simp [Ring.lie_def]

end

/-- For an exponential list with no linear term, the first three conjugation
coefficients are brackets. Conjugation takes the innermost generator first. -/
theorem conjCoeff_reverse_get_of_one_eq_zero (l : List A) (B : A)
    (h1 : expListTerm l 1 = 0) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3) :
    TrotterError.conjCoeff l.reverse.get B n = ⁅expListTerm l n, B⁆ := by
  rw [← coeff_expListSeries_conjugate, List.ofFn_get, List.reverse_reverse,
    ← coeff_expListSeries]
  exact coeff_conjugate_of_one_eq_zero _ _ B (expListSeries_mul_reverse_neg l)
    (by simp [expListSeries]) (by simp [expListSeries])
    (by rwa [coeff_expListSeries]) hn hn'

/-- For generators summing to zero, the first correction to a series starting at
degree `n` is the quadratic conjugation of its leading coefficient. -/
theorem coeff_expListSeries_mul_reverse_add_two (l : List A) (T : PowerSeries A) (n : ℕ)
    (hl : l.sum = 0) (hT : ∀ k < n, coeff k T = 0) :
    coeff (n + 2) (expListSeries l * T * expListSeries l.reverse) =
      coeff (n + 2) T + TrotterError.conjCoeff l.reverse.get (coeff n T) 2 := by
  have h1 : expListTerm l 1 = 0 := (expListTerm_one l).trans hl
  have h2 := coeff_expListSeries_reverse_two_of_one_eq_zero l ((coeff_expListSeries l 1).trans h1)
  simp only [coeff_expListSeries] at h2
  rw [conjCoeff_reverse_get_of_one_eq_zero l _ h1 (by decide) (by decide)]
  -- Factor out the initial power so only the degree-two Cauchy sum remains.
  obtain ⟨S, rfl⟩ := X_pow_dvd_iff.mpr hT
  rw [← mul_assoc (expListSeries l), (commute_X_pow _ n).eq, mul_assoc (X ^ n),
    mul_assoc (X ^ n), Nat.add_comm n 2, coeff_X_pow_mul, coeff_X_pow_mul]
  have hS : coeff n (X ^ n * S) = coeff 0 S := by simpa using coeff_X_pow_mul S n 0
  norm_num [hS, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, hl, h2, Ring.lie_def]
  abel

end FQFP
