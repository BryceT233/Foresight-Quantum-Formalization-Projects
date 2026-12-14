/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.Defect
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.DefectSeries
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.Half
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.Taylor
import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.LocalError

/-!
# The leading even coefficients of the Suzuki half-defect

The previously certified product jet is transported into the symmetric moving
frame. Unit-constant transport preserves the leading residual coefficient, so
the constant and quadratic half-defect coefficients vanish and its quartic
coefficient is `5/2` times the quintic Lie polynomial.

## Main results

* `fiveStageStrangProduct_eq_symmetricExpProduct`: the actual symmetric factorization.
* `groupedConjCoeff_fiveStageStrang_even`: the three even coefficients through degree four.
-/

@[expose] public noncomputable section

open NormedSpace Finset PowerSeries TrotterError
open scoped RealScalar

namespace FQFP.BCH

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The six ordered half-generators of the five-stage Strang composition. -/
def fiveStageStrangHalfGenerator (a b : A) (p : ℝ) : Fin 6 → A :=
  ![(p / 2) • a, p • b, p • a, p • b, ((1 - 3 * p) / 2) • a,
    ((1 - 4 * p) / 2) • b]

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Finite indexing lists exactly the existing half-arguments at unit time. -/
theorem fiveStageStrangHalfGenerator_ofFn (a b : A) (p : ℝ) :
    List.ofFn (fiveStageStrangHalfGenerator a b p) =
      fiveStageStrangHalfArguments a b p 1 := by
  simp [fiveStageStrangHalfGenerator, fiveStageStrangHalfArguments, List.ofFn_succ]

/-- The half-arguments scale homogeneously with time. -/
lemma fiveStageStrangHalfArguments_smul (a b : A) (p t : ℝ) :
    fiveStageStrangHalfArguments a b p t =
      (fiveStageStrangHalfArguments a b p 1).map (fun Z ↦ t • Z) := by
  simp only [fiveStageStrangHalfArguments, List.map_cons, List.map_nil, smul_smul, mul_one]
  simp only [List.cons.injEq, and_true]
  exact ⟨by module, by module, by module, by module, by module, by module⟩

end

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- The actual Suzuki product is the symmetric product of its six half-generators. -/
theorem fiveStageStrangProduct_eq_symmetricExpProduct (a b : A) (p t : ℝ) :
    fiveStageStrangProduct a b p t =
      symmetricExpProduct (List.ofFn (fiveStageStrangHalfGenerator a b p)) t := by
  rw [fiveStageStrangProduct_eq_half_mul_reverse, symmetricExpProduct,
    fiveStageStrangHalfGenerator_ofFn, fiveStageStrangHalfProduct,
    fiveStageStrangReverseHalfProduct, fiveStageStrangHalfArguments_smul]
  simp [expListProduct, List.map_map, List.map_reverse, Function.comp_def]

/-- The formal symmetric half-product has the actual Suzuki product's certified jet. -/
lemma coeff_symmetricHalfSeries_fiveStageStrang (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) (n : Fin 6) :
    coeff n (expListSeries (List.ofFn (fiveStageStrangHalfGenerator a b p)) *
      expListSeries (List.ofFn (fiveStageStrangHalfGenerator a b p)).reverse) =
      (Nat.factorial n : ℚ)⁻¹ • (a + b) ^ (n : ℕ) +
        if n = 5 then suzukiQuinticTerm a b p else 0 := by
  let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
  have hf : fiveStageStrangProduct a b p =
      fun t : ℝ ↦ ((l ++ l.reverse).map fun Z ↦ exp (t • Z)).prod := by
    funext t
    rw [fiveStageStrangProduct_eq_symmetricExpProduct]
    simp [symmetricExpProduct, expListProduct, l, mul_assoc]
  have hd := iteratedDeriv_fiveStageStrangProduct_zero a b p (n : ℕ)
  rw [hf, iteratedDeriv_prod_exp_smul_zero] at hd
  have he := (smul_right_injective A (by positivity : (Nat.factorial n : ℝ) ≠ 0)) hd
  rw [← expListSeries_append, coeff_expListSeries, he]
  have hbound := n.isLt
  have hn : (n : ℕ) ≠ 6 := by lia
  simpa [Fin.ext_iff, hn] using
    expListTerm_fiveStageStrang_through_six a b p hp ⟨n, by lia⟩

/-- The symmetric residual has no terms below degree four, whose coefficient is `5 L₅`. -/
lemma coeff_symmetricResidualSeries_fiveStageStrang (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) (n : Fin 5) :
    let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
    coeff n (seriesDerivative (expListSeries l * expListSeries l.reverse) -
      (1 / 2 : ℝ) • (C (a + b) * (expListSeries l * expListSeries l.reverse) +
        (expListSeries l * expListSeries l.reverse) * C (a + b))) =
      if n = 4 then (5 : ℝ) • suzukiQuinticTerm a b p else 0 := by
  dsimp only
  have hbound := n.isLt
  rw [map_sub, coeff_seriesDerivative, coeff_smul, map_add, coeff_C_mul, coeff_mul_C,
    coeff_symmetricHalfSeries_fiveStageStrang a b p hp ⟨n + 1, by lia⟩,
    coeff_symmetricHalfSeries_fiveStageStrang a b p hp ⟨n, by lia⟩]
  generalize a + b = G
  generalize suzukiQuinticTerm a b p = L
  fin_cases n <;> norm_num [Fin.ext_iff, pow_succ, mul_assoc,
    ← Rat.cast_smul_eq_qsmul ℝ, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc]
  all_goals module

/-- The reflected half-defect agrees with the symmetric residual through degree four. -/
theorem coeff_suzuki_evenHalfDefect_through_four (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) (n : ℕ) (hn : n < 5) :
    let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
    coeff n (halfDefectSeries l (a + b) - halfDefectSeries (l.map Neg.neg) (-(a + b))) =
      if n = 4 then (5 : ℝ) • suzukiQuinticTerm a b p else 0 := by
  let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
  let T := halfDefectSeries l (a + b) - halfDefectSeries (l.map Neg.neg) (-(a + b))
  have hd (k : ℕ) (hk : k < 5) :
      coeff k (expListSeries l * T * expListSeries l.reverse) =
        if k = 4 then (5 : ℝ) • suzukiQuinticTerm a b p else 0 := by
    rw [← symmetricResidualSeries_eq_halfDefect l (a + b)]
    simpa [Fin.ext_iff, l] using coeff_symmetricResidualSeries_fiveStageStrang a b p hp ⟨k, hk⟩
  refine (coeff_middle_eq_of_lt_eq_zero (expListSeries l) T (expListSeries l.reverse)
    (by simp) (by simp) n ?_).trans (hd n hn)
  intro k hk
  rw [hd k (hk.trans hn), ite_eq_right (by lia)]

/-- The constant and quadratic half-defect coefficients vanish and the quartic is `5 L₅ / 2`. -/
theorem groupedConjCoeff_fiveStageStrang_even (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) (n : Fin 3) :
    groupedConjCoeff (fun i ↦ -fiveStageStrangHalfGenerator a b p i)
      (fiveStageStrangHalfGenerator a b p) (-(1 / 2 : ℝ) • (a + b)) (2 * (n : ℕ)) =
      if n = 2 then (5 / 2 : ℝ) • suzukiQuinticTerm a b p else 0 := by
  have ht := coeff_suzuki_evenHalfDefect_through_four a b p hp (2 * (n : ℕ)) (by lia)
  dsimp only at ht
  rw [map_sub, coeff_halfDefectSeries_neg, coeff_halfDefectSeries, pow_succ,
    (even_two_mul _).neg_one_pow, one_mul, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ] at ht
  have hn : 2 * (n : ℕ) = 4 ↔ n = 2 := by lia
  apply smul_right_injective A (by norm_num : (2 : ℝ) ≠ 0)
  simpa only [hn, smul_ite, smul_zero, smul_smul, show (2 : ℝ) * (5 / 2) = 5 by norm_num] using ht

/-- The three even coefficients used by the local error bounds. -/
theorem groupedConjCoeff_fiveStageStrang_zero_two_four (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) :
    let c := groupedConjCoeff (fun i ↦ -fiveStageStrangHalfGenerator a b p i)
      (fiveStageStrangHalfGenerator a b p) (-(1 / 2 : ℝ) • (a + b))
    c 0 = 0 ∧ c 2 = 0 ∧ c 4 = (5 / 2 : ℝ) • suzukiQuinticTerm a b p := by
  have he := groupedConjCoeff_fiveStageStrang_even a b p hp
  exact ⟨by simpa using he 0, by simpa using he 1, by simpa using he 2⟩

/-- Reflecting and adding the degree-five polynomial leaves exactly the quintic defect term. -/
theorem sum_groupedConjCoeff_fiveStageStrang_reflected (a b : A) (p x : ℝ)
    (hp : IsSuzukiCubic p) :
    let c := groupedConjCoeff (fun i ↦ -fiveStageStrangHalfGenerator a b p i)
      (fiveStageStrangHalfGenerator a b p) (-(1 / 2 : ℝ) • (a + b))
    (∑ k ∈ range 6, x ^ k • c k) + (∑ k ∈ range 6, (-x) ^ k • c k) =
      (5 * x ^ 4) • suzukiQuinticTerm a b p := by
  dsimp only
  obtain ⟨h0, h2, h4⟩ := groupedConjCoeff_fiveStageStrang_zero_two_four a b p hp
  simpa only [add_smul, sum_add_distrib] using sum_even_pow_smul_eq_quartic _ _ h0 h2 h4 x

end

end FQFP.BCH
