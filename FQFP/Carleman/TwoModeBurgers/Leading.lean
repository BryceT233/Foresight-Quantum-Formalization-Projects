/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Carleman.TwoModeBurgers.Monomials

/-!
# Leading coefficients of two-mode Lie iterates

The coefficient recurrences in this file isolate the highest-degree terms
without expanding the full iterated polynomial.
-/

@[expose] public section

noncomputable section

namespace TwoModeBurgers

open MvPolynomial

private lemma coefficient_second_mul (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    (X 1 * p).coeff (Finsupp.single 0 i + Finsupp.single 1 (j + 1)) =
      p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  simpa using coeff_second_pow_mul p 1 i (j + 1)

private lemma coefficient_pderiv_second (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    (pderiv 1 p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      (j + 1 : ℝ) * p.coeff (Finsupp.single 0 i + Finsupp.single 1 (j + 1)) := by
  simp [coeff_pderiv, Finsupp.single_add, add_comm, add_left_comm, mul_comm]

private lemma coeff_X_mul_pderiv (p : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    (X i * pderiv i p).coeff d = (d i : ℝ) * p.coeff d := by
  by_cases hi : i ∈ d.support
  · have hsingle : Finsupp.single i 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hrestore := tsub_add_cancel_of_le hsingle
    have hval := congrArg (fun e : Fin 2 →₀ ℕ ↦ (e i : ℝ)) hrestore
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at hval
    rw [coeff_X_mul', ite_eq_left hi, coeff_pderiv, hrestore, hval, mul_comm]
  · simp [coeff_X_mul', hi, Finsupp.notMem_support_iff.mp hi]

private lemma lieDerivation_eq_pderiv (α γ β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (mkDerivation ℝ (vectorField α γ β)) p =
      C (-α) * X 0 * pderiv 0 p + C β * X 1 * X 0 * pderiv 0 p +
        C (-γ) * X 1 * pderiv 1 p + C (-β) * X 0 ^ 2 * pderiv 1 p := by
  calc
    (mkDerivation ℝ (vectorField α γ β)) p =
        vectorField α γ β 0 * pderiv 0 p +
          vectorField α γ β 1 * pderiv 1 p := by
      rw [mkDerivation_eq_sum_pderiv]
      simp [Fin.sum_univ_two, smul_eq_mul]
    _ = _ := by
      simp only [vectorField, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- The Lie derivative at `aⁱ b^(j+1)` receives a diagonal term and up to two nonlinear terms. -/
private theorem coefficient_lieDerivation_succ (α γ β : ℝ) (i j : ℕ)
    (p : MvPolynomial (Fin 2) ℝ) :
    ((mkDerivation ℝ (vectorField α γ β)) p).coeff
        (Finsupp.single 0 i + Finsupp.single 1 (j + 1)) =
      -((i : ℝ) * α + γ * (j + 1 : ℝ)) * p.coeff (Finsupp.single 0 i + Finsupp.single 1 (j + 1)) +
        (i : ℝ) * β * p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) -
        (if 2 ≤ i then β * (j + 2 : ℝ) *
          p.coeff (Finsupp.single 0 (i - 2) + Finsupp.single 1 (j + 2)) else 0) := by
  rw [lieDerivation_eq_pderiv]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_assoc, coeff_C_mul,
    coefficient_second_mul, coeff_X_mul_pderiv, coeff_first_pow_mul, coefficient_pderiv_second,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne Fin.zero_ne_one,
    Finsupp.single_eq_of_ne Fin.zero_ne_one.symm, zero_add, add_zero]
  split_ifs <;> push_cast <;> ring

/-- The `a b^(j+1)` coefficient obeys a triangular recurrence. -/
theorem coefficient_one_lieDerivation (α γ β : ℝ) (j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    ((mkDerivation ℝ (vectorField α γ β)) p).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 (j + 1)) =
      -(α + γ * (j + 1 : ℝ)) *
          p.coeff (Finsupp.single 0 1 + Finsupp.single 1 (j + 1)) +
        β * p.coeff (Finsupp.single 0 1 + Finsupp.single 1 j) := by
  simpa using coefficient_lieDerivation_succ α γ β 1 j p

/-- The `a² b^(j+1)` coefficient has two incoming nonlinear terms. -/
theorem coefficient_two_lieDerivation (α γ β : ℝ) (j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    ((mkDerivation ℝ (vectorField α γ β)) p).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (j + 1)) =
      -(2 * α + γ * (j + 1 : ℝ)) *
          p.coeff (Finsupp.single 0 2 + Finsupp.single 1 (j + 1)) +
        2 * β * p.coeff (Finsupp.single 0 2 + Finsupp.single 1 j) -
          β * (j + 2 : ℝ) * p.coeff (Finsupp.single 0 0 + Finsupp.single 1 (j + 2)) := by
  simpa using coefficient_lieDerivation_succ α γ β 2 j p

/-- Pure powers of `b` only undergo the linear damping term. -/
theorem coefficient_zero_lieDerivation (α γ β : ℝ) (j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    ((mkDerivation ℝ (vectorField α γ β)) p).coeff
        (Finsupp.single 0 0 + Finsupp.single 1 (j + 1)) =
      -(γ * (j + 1 : ℝ)) *
        p.coeff (Finsupp.single 0 0 + Finsupp.single 1 (j + 1)) := by
  simpa using coefficient_lieDerivation_succ α γ β 0 j p

/-- Each Lie derivative multiplies the coefficient of a pure positive power
of the second coordinate by its linear damping rate. -/
theorem coefficient_zero_lieIterate (α γ β : ℝ) (n j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n]) p).coeff
        (Finsupp.single 0 0 + Finsupp.single 1 (j + 1)) =
      (-(γ * (j + 1 : ℝ))) ^ n * p.coeff (Finsupp.single 0 0 + Finsupp.single 1 (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coefficient_zero_lieDerivation, ih, pow_succ', mul_assoc]

/-- Coefficients above the total degree vanish. -/
lemma coefficient_eq_zero_of_totalDegree_lt (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ)
    (h : p.totalDegree < i + j) : p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  simpa only [← Finsupp.degree_apply, degree_exponent_pair] using h

/-- A nonzero `aⁱ bʲ` coefficient witnesses the lower bound `i + j` on total degree. -/
lemma add_le_totalDegree_of_coeff_ne_zero {p : MvPolynomial (Fin 2) ℝ} {i j : ℕ}
    (h : p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0) :
    i + j ≤ p.totalDegree := by
  rw [← degree_exponent_pair]
  exact le_totalDegree (mem_support_iff.mpr h)

/-- For an observable of degree at most `j + 1`, the first Lie derivative
determines the `a² b^(j+n)` coefficient of every subsequent iterate. -/
theorem coefficient_two_lieIterate_of_totalDegree_le (α γ β : ℝ) (n j : ℕ)
    (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ j + 1) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 1]) p).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (j + n)) =
      (2 * β) ^ n * ((mkDerivation ℝ (vectorField α γ β)) p).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc j n 1, coefficient_two_lieDerivation]
    have hdeg := lieIterate_totalDegree_le α γ β (n + 1) p
    rw [coefficient_eq_zero_of_totalDegree_lt _ 2 (j + n + 1) (by lia),
      coefficient_zero_lieIterate α γ β (n + 1) (j + n + 1),
      coefficient_eq_zero_of_totalDegree_lt p 0 (j + n + 2) (by lia), ih]
    simp [pow_succ', mul_assoc]

/-- If the iterate at step `m` has degree at most `j + 1`, the coefficient at step `m + 1`
determines the `a² b^(j+n)` coefficient after another `n` steps. -/
theorem coefficient_two_lieIterate_add_of_totalDegree_le (α γ β : ℝ) (m n j : ℕ)
    (p : MvPolynomial (Fin 2) ℝ)
    (hp : (((mkDerivation ℝ (vectorField α γ β))^[m]) p).totalDegree ≤ j + 1) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 1 + m]) p).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (j + n)) =
      (2 * β) ^ n * (((mkDerivation ℝ (vectorField α γ β))^[m + 1]) p).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 j) := by
  rw [Function.iterate_add_apply _ (n + 1) m, Function.iterate_succ_apply' _ m]
  exact coefficient_two_lieIterate_of_totalDegree_le α γ β n j _ hp

/-- With nonzero coupling, a nonzero `a² b^j` coefficient at step `m + 1` makes the
degree bound from step `m` sharp at step `m + 1 + n`. -/
theorem lieIterate_add_totalDegree_eq_of_coefficient_two_ne_zero (α γ β : ℝ) (hβ : β ≠ 0)
    (m n j : ℕ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : (((mkDerivation ℝ (vectorField α γ β))^[m]) p).totalDegree ≤ j + 1)
    (hseed : (((mkDerivation ℝ (vectorField α γ β))^[m + 1]) p).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 j) ≠ 0) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 1 + m]) p).totalDegree = j + n + 2 := by
  apply le_antisymm
  · rw [Function.iterate_add_apply]
    have h := lieIterate_totalDegree_le α γ β (n + 1)
      (((mkDerivation ℝ (vectorField α γ β))^[m]) p)
    lia
  · have hcoeff : (((mkDerivation ℝ (vectorField α γ β))^[n + 1 + m]) p).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 (j + n)) ≠ 0 := by
      rw [coefficient_two_lieIterate_add_of_totalDegree_le α γ β m n j p hp]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hβ)) hseed
    have h := add_le_totalDegree_of_coeff_ne_zero hcoeff
    lia

/-- The coefficient of `a bⁿ` in the `n`th Lie derivative of `a` is `βⁿ`. -/
theorem coefficient_lieIterate_first (α γ β : ℝ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n]) (X 0)).coeff
      (Finsupp.single 0 1 + Finsupp.single 1 n) = β ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coefficient_one_lieDerivation]
    have hdeg := (lieIterate_coordinate_totalDegree_le α γ β n).1
    have hzero : (((mkDerivation ℝ (vectorField α γ β))^[n]) (X 0)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 (n + 1)) = 0 :=
      coefficient_eq_zero_of_totalDegree_lt _ _ _ (by lia)
    rw [hzero, ih]
    simp [pow_succ, mul_comm]

/-- For nonzero coupling, the `n`th coordinate iterate has degree exactly `n + 1`. -/
theorem lieIterate_first_totalDegree (α γ β : ℝ) (hβ : β ≠ 0) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n]) (X 0)).totalDegree = n + 1 := by
  have hcoeff : (((mkDerivation ℝ (vectorField α γ β))^[n]) (X 0)).coeff
      (Finsupp.single 0 1 + Finsupp.single 1 n) ≠ 0 := by
    rw [coefficient_lieIterate_first]
    exact pow_ne_zero n hβ
  have hlow := add_le_totalDegree_of_coeff_ne_zero hcoeff
  have hhigh := (lieIterate_coordinate_totalDegree_le α γ β n).1
  lia

private lemma coefficient_lieDerivation_second_base (α γ β : ℝ) :
    ((mkDerivation ℝ (vectorField α γ β))
      (X 1)).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 0) = -β := by
  rw [mkDerivation_X]
  simp only [vectorField, Matrix.cons_val_one]
  simp [X_pow_eq_monomial]

/-- The coefficient of `a² bⁿ` in the `(n+1)`st iterate of `b`. -/
theorem coefficient_lieIterate_second (α γ β : ℝ) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 1]) (X 1)).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 n) =
      -(2 ^ n * β ^ (n + 1)) := by
  simpa only [zero_add, coefficient_lieDerivation_second_base, mul_pow, mul_neg,
    pow_succ β, mul_assoc] using
    coefficient_two_lieIterate_of_totalDegree_le α γ β n 0 (X 1) (by simp)

/-- For nonzero coupling, the second coordinate iterates also have exact degree. -/
theorem lieIterate_second_totalDegree (α γ β : ℝ) (hβ : β ≠ 0) (n : ℕ) :
    (((mkDerivation ℝ (vectorField α γ β))^[n + 1]) (X 1)).totalDegree = n + 2 := by
  simpa only [zero_add] using
    lieIterate_add_totalDegree_eq_of_coefficient_two_ne_zero α γ β hβ 0 n 0 (X 1)
      (by simp) (by
        simpa only [zero_add, Function.iterate_one, coefficient_lieDerivation_second_base,
          neg_ne_zero] using hβ)

end TwoModeBurgers
