/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.BCH.StrangClock

/-!
# Cubic recursion for a symmetric exponential product

Enclosing a palindrome in two half steps adds the binary cubic BCH term to its
cubic logarithm. This recursion works equally for physical matrices and for
translating clock operators.
-/

@[expose] public noncomputable section

namespace FQFP

open PowerSeries Finset

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- At third order the logarithm of a palindrome is its discrepancy from the
exponential of its total generator. -/
theorem expListLogCoeff_three_of_reverse_eq (l : List A) (hl : l.reverse = l) :
    expListLogCoeff l 3 = expListTerm l 3 - (1 / 6 : ℚ) • l.sum ^ 3 := by
  norm_num [expListLogCoeff, sum_range_succ, positivePowerCoeff,
    expListTerm_two_of_reverse_eq l hl, smul_mul_assoc, mul_smul_comm, ← pow_succ,
    ← pow_succ', smul_smul]
  rw [← sq, ← pow_succ']
  module

omit [Algebra ℚ A] in
private theorem coeff_three_mul_of_vanish (P V Q : PowerSeries A)
    (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1)
    (h₀ : coeff 0 V = 0) (h₁ : coeff 1 V = 0) (h₂ : coeff 2 V = 0) :
    coeff 3 (P * V * Q) = coeff 3 V := by
  norm_num [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    hP, hQ, h₀, h₁, h₂]

/-- A new pair of outer half steps adds the cubic of the outer generator and the
sum of the inner generators. The full inner cubic is retained. -/
theorem expListLogCoeff_three_sandwich (x : A) (l : List A) (hl : l.reverse = l) :
    let a := (2 : ℚ)⁻¹ • x
    expListLogCoeff ((a :: l) ++ [a]) 3 =
      symmetricBchCubicLieTerm x l.sum + expListLogCoeff l 3 := by
  let a := (2 : ℚ)⁻¹ • x
  let E := exponentialCurve a
  let U := expListSeries l
  let V := exponentialCurve l.sum
  have he : coeff 3 (E * (U - V) * E) = coeff 3 (U - V) := by
    apply coeff_three_mul_of_vanish <;>
      norm_num [E, U, V, expListTerm_two_of_reverse_eq l hl, Nat.factorial, expListSeries]
  have hs : ((a :: l) ++ [a]).reverse = (a :: l) ++ [a] := by simp [hl]
  have hsingle (z : A) : expListSeries [z] = exponentialCurve z := by
    simp [expListSeries_cons_eq_exponentialCurve, expListSeries_nil]
  have hh : expListTerm ((a :: l) ++ [a]) 3 - expListTerm [a, l.sum, a] 3 =
      expListTerm l 3 - (1 / 6 : ℚ) • l.sum ^ 3 := by
    rw [← coeff_expListSeries, ← coeff_expListSeries, expListSeries_append,
      expListSeries_cons_eq_exponentialCurve, hsingle, expListSeries_cons_eq_exponentialCurve,
      expListSeries_cons_eq_exponentialCurve, hsingle, ← mul_assoc]
    simpa [E, U, V, mul_sub, sub_mul, Nat.factorial] using he
  change expListLogCoeff ((a :: l) ++ [a]) 3 = _
  rw [← symmetricBchLieCoeff_three, symmetricBchLieCoeff_eq_expListLogCoeff,
    expListLogCoeff_three_of_reverse_eq _ hs, expListLogCoeff_three_of_reverse_eq _ (by simp),
    expListLogCoeff_three_of_reverse_eq _ hl]
  change expListTerm ((a :: l) ++ [a]) 3 - _ = expListTerm [a, l.sum, a] 3 - _ + _
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  dsimp only [a] at hh ⊢
  rw [sub_eq_iff_eq_add.mp hh]
  abel

/-- A single exponential has a linear logarithm. -/
theorem expListLogCoeff_singleton_of_ne_one (x : A) (n : ℕ) (hn : n ≠ 1) :
    expListLogCoeff [x] n = 0 := by
  rw [← coeff_formalLog_expListSeries, expListSeries_cons_eq_exponentialCurve, expListSeries_nil,
    mul_one, ← formalExp_monomial_one, formalLog_formalExp]
  · simp [coeff_monomial, hn]
  · rw [← coeff_zero_eq_constantCoeff_apply]; simp [coeff_monomial]

/-- Adding an outer Strang pair to a clocked palindrome preserves the inner
cubic correction and adds a binary cubic depending on the inner sum. -/
theorem strangClockCorrection_cons_three (D : Module.End ℚ A) (b : ℚ) (x y : A) (l : List A) :
    strangClockCorrection D b (x :: y :: l) 3 =
      symmetricBchCubicLieTerm (clockField D (2 * b) x) (clockField D (-b) (y :: l).sum) 1 +
        strangClockCorrection D (-b) (y :: l) 3 := by
  let v := strangClockFields D (-b) (y :: l)
  have he : (2 : ℚ)⁻¹ • clockField D (2 * b) x = clockField D b ((2 : ℚ)⁻¹ • x) := by
    simp [clockField, smul_add, smul_smul]
  have h := expListLogCoeff_three_sandwich (clockField D (2 * b) x) v
    (strangClockFields_reverse ..)
  dsimp only at h
  rw [he, sum_strangClockFields] at h
  apply_fun (fun f : Module.End ℚ A ↦ f 1) at h
  simpa [strangClockCorrection, strangClockFields, strangClockStages, v] using h

/-- Cubic physical Strang error assembled from the binary cubic at each outer pair. -/
def strangCubicTerm : List A → A
  | [] | [_] => 0
  | x :: y :: l => symmetricBchCubicLieTerm x (y :: l).sum + strangCubicTerm (y :: l)

/-- Forgetting the clock directions gives the physical product with the usual Strang cubic. -/
theorem expListLogCoeff_physicalStages_three (b : ℚ) (l : List A) :
    expListLogCoeff ((strangClockStages b l).map Prod.snd) 3 = strangCubicTerm l := by
  have hs (c : ℚ) (w : List A) : ((strangClockStages c w).map Prod.snd).sum = w.sum := by
    induction w generalizing c with
    | nil => simp [strangClockStages]
    | cons x v ih =>
      cases v with
      | nil => simp [strangClockStages]
      | cons y ys =>
        simp only [strangClockStages, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        rw [ih (-c)]
        simp only [List.sum_cons]
        module
  match l with
  | [] | [_] =>
    simp [strangClockStages, strangCubicTerm, expListLogCoeff_singleton_of_ne_one]
  | x :: y :: l =>
    let v := (strangClockStages (-b) (y :: l)).map Prod.snd
    have hr : v.reverse = v := by
      exact List.map_reverse .. |>.symm.trans (congrArg (List.map Prod.snd)
        (strangClockStages_reverse (-b) (y :: l)))
    have hh := expListLogCoeff_three_sandwich x v hr
    dsimp only at hh
    rw [hs, expListLogCoeff_physicalStages_three (-b) (y :: l)] at hh
    simpa [strangClockStages, strangCubicTerm, v] using hh

end FQFP
