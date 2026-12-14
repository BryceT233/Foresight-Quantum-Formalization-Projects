/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Word.CoeffTable
public import FQFP.RingTheory.PowerSeries.Noncommutative.Coefficients
import Mathlib.Algebra.BigOperators.Fin

/-!
# Powers of positive-degree word series

Each convolution may collect equal words before the next multiplication. Evaluation
only needs the input coefficients through the requested degree.
-/

@[expose] public section

namespace FQFP.CoeffWordTable

variable {R κ : Type*}

/-- The degree-`n` coefficient of the `k`th power, omitting the input's constant term. -/
def positivePowerTable [One R] [Mul R] (coeff : ℕ → Table R κ)
    (collect : Table R κ → Table R κ) : ℕ → ℕ → Table R κ
  | 0, n => if n = 0 then unit else []
  | k + 1, n => collect ((List.range (n - k)).flatMap fun i ↦
      mul (coeff (i + 1)) (positivePowerTable coeff collect k (n - (i + 1))))

/-- Collection preserves each power coefficient if it preserves evaluation of the tables. -/
theorem eval_positivePowerTable {K A : Type*} [Semiring R] [CommSemiring K] [Semiring A]
    [Algebra K A] (f : R →+* K) (letters : κ → A) (coeff : ℕ → Table R κ)
    (collect : Table R κ → Table R κ) (hc : ∀ t, eval f letters (collect t) = eval f letters t)
    (u : ℕ → A) (k n : ℕ) (hu : ∀ i, 0 < i → i ≤ n → eval f letters (coeff i) = u i) :
    eval f letters (positivePowerTable coeff collect k n) = positivePowerCoeff u k n := by
  induction k generalizing n with
  | zero => by_cases h : n = 0 <;> simp [positivePowerTable, positivePowerCoeff, h, eval_unit,
      eval_nil]
  | succ k ih =>
    rw [positivePowerTable, hc, eval_flatMap_range, positivePowerCoeff]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [eval_mul, hu (i + 1) (by lia) (by lia), ih _ (fun j hj hjn => hu j hj (by lia))]

end FQFP.CoeffWordTable

namespace FQFP

/-- Lists of `k` positive parts of total degree `n`, in lexicographic order. -/
def positiveCompositions : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | k + 1, n => (List.ofFn fun i : Fin (n - k) ↦
      (positiveCompositions k (n - (i + 1))).map ((i.val + 1) :: ·)).flatten

/-- A positive-power coefficient is the sum of ordered products over the compositions
of the total degree into the prescribed number of factors. -/
theorem sum_positiveCompositions {A : Type*} [Semiring A] (u : ℕ → A) (k n : ℕ) :
    ((positiveCompositions k n).map fun w ↦ (w.map u).prod).sum = positivePowerCoeff u k n := by
  induction k generalizing n with
  | zero => by_cases hn : n = 0 <;> simp [positiveCompositions, positivePowerCoeff, hn]
  | succ k ih =>
    rw [positiveCompositions, positivePowerCoeff, ← Fin.sum_univ_eq_sum_range]
    simp [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      List.sum_map_mul_left, ih]

end FQFP
