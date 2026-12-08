/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Lie.HomogeneousConvolution
public import FQFP.Algebra.Lie.BCH.SymmetricRecurrence
public import FQFP.Algebra.Lie.BCH.SymmetricProduct

/-!
# Formal series semantics of homogeneous Lie convolution

The positive adjoint convolution is the coefficient of an actual iterated
adjoint in the formal series algebra. The range pruning follows from its
minimum homogeneous degree, without expanding associative words.

## Main results

* `FQFP.toPolynomial_positiveAdCoeff` realizes positive convolution as a coefficient of iterated
  adjoint action.
* `FQFP.coeff_adjointSeriesApply_eq_symmetricBchRhs` extracts the finite homogeneous recurrence from
  the Bernoulli series.
-/

@[expose] public noncomputable section

namespace FQFP

open Finset PolynomialModule PowerSeries

variable {A : Type*} [Ring A] [Algebra ℚ A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Realize a positive family of finite Lie polynomials as an associative formal series. -/
def homogeneousLieSeries (u : ℕ → PolynomialModule ℚ A) : PowerSeries (Polynomial A) :=
  positiveSeries fun n ↦ toPolynomial (u n)

@[simp]
theorem constantCoeff_homogeneousLieSeries (u : ℕ → PolynomialModule ℚ A) :
    constantCoeff (homogeneousLieSeries u) = 0 := by
  simp only [homogeneousLieSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_positiveSeries_zero]

omit [Algebra ℚ A] in
theorem linearSeries_eq_monomial (a : A) :
    linearSeries a = PowerSeries.monomial 1 (Polynomial.C a) := by
  rw [linearSeries, monomial_eq_C_mul_X_pow, pow_one, (commute_X _).eq]

/-- Positive adjoint convolution is the actual total-degree coefficient of an iterated adjoint. -/
theorem toPolynomial_positiveAdCoeff (u : ℕ → PolynomialModule ℚ A) (a : A) (j n : ℕ) :
    toPolynomial (positiveAdCoeff u a j n) =
      PowerSeries.coeff n
        ((LieAlgebra.ad ℚ (PowerSeries (Polynomial A)) (homogeneousLieSeries u) ^ j)
          (linearSeries a)) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, linearSeries_eq_monomial]
    simp only [positiveAdCoeff, PowerSeries.coeff_monomial]
    split_ifs <;> simp
  | succ j ih =>
    rw [positiveAdCoeff_succ_eq_sum_range, pow_succ', mul_apply_eq_comp,
      ← seriesLinearAction_adjointSeries,
      coeff_seriesLinearAction, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ']
    simp only [map_sum, toPolynomial_lieBracket, ih, coeff_adjointSeries, homogeneousLieSeries,
      coeff_positiveSeries_zero, map_zero, LinearMap.zero_apply, add_zero,
      coeff_positiveSeries_succ, LieAlgebra.ad_apply]

private theorem coeff_symmetricBernoulli (j : ℕ) :
    PowerSeries.coeff j (bernoulliPowerSeries ℚ + (2 : ℚ)⁻¹ • PowerSeries.X) =
      if j = 0 then 1 else if j % 2 = 0 then bernoulli j / (j.factorial : ℚ) else 0 := by
  rw [← bernoulliPowerSeries_mul_half_exp_add_one, coeff_bernoulliPowerSeries_mul_half_exp_add_one]

/-- Extracting the even Bernoulli adjoint equation gives the finite homogeneous right-hand side. -/
theorem coeff_adjointSeriesApply_eq_symmetricBchRhs (u : ℕ → PolynomialModule ℚ A)
    (a : A) (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n (adjointSeriesApply
      (bernoulliPowerSeries ℚ + (2 : ℚ)⁻¹ • PowerSeries.X)
      (homogeneousLieSeries u) (linearSeries a)) = toPolynomial (symmetricBchRhs u a n) := by
  let g (j : ℕ) := PowerSeries.coeff j
      (bernoulliPowerSeries ℚ + (2 : ℚ)⁻¹ • PowerSeries.X) •
    toPolynomial (positiveAdCoeff u a j n)
  let evenIndex : ℕ ↪ ℕ := ⟨fun p => 2 * (p + 1), by
    intro p q h
    lia⟩
  calc
    _ = ∑ j ∈ range (n + 1), g j := by
      rw [coeff_adjointSeriesApply _ _ _ (constantCoeff_homogeneousLieSeries u)]
      simp only [g, ← toPolynomial_positiveAdCoeff]
    _ = ∑ j ∈ (range ((n - 1) / 2)).map evenIndex, g j := by
      symm
      apply sum_subset
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := mem_map.mp hj
        have hp' := mem_range.mp hp
        apply mem_range.mpr
        change 2 * (p + 1) < n + 1
        lia
      · intro j _ hj
        by_cases hj0 : j = 0
        · subst j
          simp [g, show n ≠ 1 by lia]
        by_cases he : j % 2 = 0
        · have hjn : n < j + 1 := by
            by_contra h
            apply hj
            refine mem_map.mpr ⟨j / 2 - 1, mem_range.mpr (by lia), ?_⟩
            change 2 * (j / 2 - 1 + 1) = j
            lia
          simp [g, positiveAdCoeff_eq_zero_of_lt _ _ _ _ hjn]
        · simp [g, coeff_symmetricBernoulli, hj0, he]
    _ = _ := by
      rw [sum_map, symmetricBchRhs, map_sum]
      refine sum_congr rfl fun p _ => ?_
      change g (2 * (p + 1)) = _
      simp [g, coeff_symmetricBernoulli]

end FQFP
