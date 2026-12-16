/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.SepticCoefficients
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.CenteredDefectSeries
public import FQFP.RingTheory.PowerSeries.Noncommutative.SepticJet

/-!
# The formal centered seventh-degree Suzuki coefficient

The full product logarithm and the half-defect recurrence describe the same
centered coefficient. All coefficient comparisons use finite Cauchy sums.

## Main results

* `expListLogCoeff_suzukiHalf_through_seven`: the formal logarithm jet.
* `coeff_suzuki_centered_seven`: the same centered product has septic coefficient `N₇`.
* `suzukiCenteredSepticTerm_eq_bch`: the exact relation between the centered and BCH terms.
-/

@[expose] public noncomputable section

open FQFP TrotterError Finset PowerSeries
open scoped RealScalar

namespace FQFP.BCH

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- The full symmetric product has its certified logarithm jet through degree seven. -/
theorem expListLogCoeff_suzukiHalf_through_seven (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) (n : Fin 8) :
    let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
    expListLogCoeff (l ++ l.reverse) n =
      if n = 1 then a + b else if n = 5 then suzukiQuinticTerm a b p else
        if n = 7 then suzukiBchSepticTerm a b p else 0 := by
  dsimp only
  have hq : Algebra.restrictScalars ℚ ℝ A = (inferInstance : Algebra ℚ A) :=
    Subsingleton.elim _ _
  by_cases hn : (n : ℕ) < 6
  · have he : expListLogCoeff
        (List.ofFn (fiveStageStrangHalfGenerator a b p) ++
          (List.ofFn (fiveStageStrangHalfGenerator a b p)).reverse) n =
        expListLogCoeff (fiveStageStrangArguments a b p 1) n := by
      apply expListLogCoeff_congr
      intro j _ hjn
      have hj6 := hjn.trans_lt hn
      rw [← coeff_expListSeries, expListSeries_append,
        coeff_symmetricHalfSeries_fiveStageStrang a b p hp ⟨j, hj6⟩,
        expListTerm_fiveStageStrang_through_six a b p hp ⟨j, Nat.lt_succ_of_lt hj6⟩]
      simp [Fin.ext_iff, hj6.ne]
    rw [he, expListLogCoeff_fiveStageStrang_through_five a b p hp ⟨n, hn⟩]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | lia
  · obtain h6 | h7 : (n : ℕ) = 6 ∨ (n : ℕ) = 7 := by lia
    · have he := expListLogCoeff_suzuki_even a b p 6 (by decide)
      rw [hq] at he
      simpa [Fin.ext_iff, h6] using he
    · unfold suzukiBchSepticTerm
      rw [hq]
      norm_num [Fin.ext_iff, h7]

/-- The complete even half-defect jet through the septic coefficient. -/
theorem coeff_suzuki_evenHalfDefect_through_six (a b : A) (p : ℝ)
    (hp : IsSuzukiCubic p) (n : Fin 7) :
    let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
    coeff n (halfDefectSeries l (a + b) -
      halfDefectSeries (l.map Neg.neg) (-(a + b))) =
        if n = 4 then (5 : ℝ) • suzukiQuinticTerm a b p else
          if n = 6 then (7 : ℝ) • suzukiDefectSepticTerm a b p else 0 := by
  dsimp only
  by_cases hn : (n : ℕ) < 5
  · simpa [Fin.ext_iff, show (n : ℕ) ≠ 6 by lia] using
      coeff_suzuki_evenHalfDefect_through_four a b p hp n hn
  rw [map_sub, coeff_halfDefectSeries_neg, coeff_halfDefectSeries]
  obtain h | h : (n : ℕ) = 5 ∨ (n : ℕ) = 6 := by lia
  · norm_num [Fin.ext_iff, h]
  · norm_num [Fin.ext_iff, h, suzukiDefectSepticTerm, smul_smul]
    module

/-- The complete centered polynomial is the actual seventh formal product coefficient. -/
theorem coeff_suzuki_centered_seven (a b : A) (p : ℝ) (hp : IsSuzukiCubic p) :
    let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
    coeff 7 (exponentialCurve (-(1 / 2 : ℝ) • (a + b)) *
      (expListSeries l * expListSeries l.reverse) *
        exponentialCurve (-(1 / 2 : ℝ) • (a + b))) =
      suzukiCenteredSepticTerm a b p := by
  let l := List.ofFn (fiveStageStrangHalfGenerator a b p)
  let H := -(1 / 2 : ℝ) • (a + b) :: l
  let T := halfDefectSeries l (a + b) - halfDefectSeries (l.map Neg.neg) (-(a + b))
  let J := exponentialCurve (-(1 / 2 : ℝ) • (a + b)) *
    (expListSeries l * expListSeries l.reverse) *
      exponentialCurve (-(1 / 2 : ℝ) • (a + b))
  have hH : H.sum = 0 := by
    simp only [H, l, List.sum_cons, fiveStageStrangHalfGenerator_ofFn,
      fiveStageStrangHalfArguments_sum, neg_smul, neg_add_cancel]
  have hTc (k : ℕ) (hk : k < 7) : coeff k T =
      if k = 4 then (5 : ℝ) • suzukiQuinticTerm a b p else
        if k = 6 then (7 : ℝ) • suzukiDefectSepticTerm a b p else 0 := by
    simpa [Fin.ext_iff, T, l] using coeff_suzuki_evenHalfDefect_through_six a b p hp ⟨k, hk⟩
  have ht : ∀ k < 4, coeff k T = 0 := by
    intro k hk
    rw [hTc k (by lia), ite_eq_right hk.ne, ite_eq_right (by lia)]
  have hd : seriesDerivative J = expListSeries H * T * expListSeries H.reverse := by
    simpa only [J, H, expListSeries_cons_eq_exponentialCurve,
      List.reverse_cons, expListSeries_append, expListSeries_nil, mul_one, mul_assoc] using
        seriesDerivative_centered_expListSeries l (a + b)
  have hc := congrArg (coeff 6) hd
  rw [coeff_expListSeries_mul_reverse_add_two H T 4 hH ht,
    show H.reverse = centeredConjugationList l (a + b) from List.reverse_cons,
    conjCoeff_suzukiCentered_two, hTc 4 (by decide), hTc 6 (by decide)] at hc
  norm_num only [coeff_seriesDerivative, ← Rat.cast_smul_eq_qsmul ℝ, ite_false, ite_true] at hc
  apply (smul_right_injective A (by norm_num : (7 : ℝ) ≠ 0))
  change (7 : ℝ) • coeff 7 J = (7 : ℝ) • suzukiCenteredSepticTerm a b p
  rw [hc]
  simp only [suzukiCenteredSepticTerm, Ring.lie_def,
    smul_add, smul_smul, smul_mul_assoc, mul_smul_comm]
  module

/-- The centered and BCH septic coefficients differ by the midpoint double commutator. -/
theorem suzukiCenteredSepticTerm_eq_bch (a b : A) (p : ℝ) (hp : IsSuzukiCubic p) :
    suzukiCenteredSepticTerm a b p = suzukiBchSepticTerm a b p +
      (1 / 24 : ℝ) • ⁅a + b, ⁅a + b, suzukiQuinticTerm a b p⁆⁆ := by
  rw [← coeff_suzuki_centered_seven a b p hp]
  have h := coeff_centered_expListSeries_seven_of_log_jet
    (List.ofFn (fiveStageStrangHalfGenerator a b p) ++
      (List.ofFn (fiveStageStrangHalfGenerator a b p)).reverse)
    (a + b) (suzukiQuinticTerm a b p) (suzukiBchSepticTerm a b p)
    (expListLogCoeff_suzukiHalf_through_seven a b p hp)
  simpa only [← expListSeries_append, ← Rat.cast_smul_eq_qsmul ℝ,
    Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, neg_div] using h

end FQFP.BCH
