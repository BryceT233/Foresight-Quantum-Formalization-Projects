/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Calculus.IteratedDeriv.Asymptotics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import FQFP.Algebra.Algebra.ScalarIdentities

/-!
# Derivatives and vanishing coefficients of vector-valued polynomials

Coefficients of a polynomial are recovered by derivatives at zero, without commutativity.

## Main results

* `TrotterError.contDiff_algebraMap`.
* `TrotterError.contDiff_algebraMap_pow`.
* `TrotterError.contDiff_monomial`.
* `TrotterError.iteratedDeriv_algebraMap_pow`.
* `TrotterError.isBigO_sum_pow_smul_iff` characterizes vanishing coefficients in a normed space.
* `TrotterError.iteratedDeriv_polynomial_zero`.
* `TrotterError.polynomial_isBigO_iff_coeffs_zero`.
-/

@[expose] public section

namespace TrotterError

open NormedSpace Asymptotics Finset
open scoped Topology BigOperators ContDiff algebraMap

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- The `algebraMap` embedding `ℝ → 𝔸` is smooth. -/
lemma contDiff_algebraMap [NormedAlgebra ℝ 𝔸] :
    ContDiff ℝ ∞ (fun τ : ℝ => (τ : 𝔸)) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (contDiff_smul_const (𝕜 := ℝ) (A := ℝ) (F := 𝔸) (v := (1 : 𝔸))
      : ContDiff ℝ ∞ (fun a : ℝ => a • (1 : 𝔸)))

/-- The real power monomial `τ ↦ (τ ^ k : 𝔸)` is smooth. -/
lemma contDiff_algebraMap_pow [NormedAlgebra ℝ 𝔸] (k : ℕ) :
    ContDiff ℝ ∞ (fun τ : ℝ => (τ ^ k : 𝔸)) := contDiff_algebraMap.pow k

/-- The 𝔸-monomial `τ ↦ c * (τ ^ k : 𝔸)` is smooth. -/
lemma contDiff_monomial [NormedAlgebra ℝ 𝔸]
    (c : 𝔸) (k : ℕ) :
    ContDiff ℝ ∞ (fun τ : ℝ => c * (τ ^ k : 𝔸)) :=
  contDiff_const.mul (contDiff_algebraMap_pow (𝔸 := 𝔸) k)

/-- The `n`-th iterated derivative of `τ ↦ (τ : 𝔸) ^ m` is
`(m.descFactorial n : ℝ) • (x : 𝔸) ^ (m - n)`. -/
lemma iteratedDeriv_algebraMap_pow [NormedAlgebra ℝ 𝔸]
    (m n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun τ : ℝ => (τ : 𝔸) ^ m) x =
      (m.descFactorial n : ℝ) • (x : 𝔸) ^ (m - n) := by
  have hfun : (fun τ : ℝ => (τ : 𝔸) ^ m) = fun τ : ℝ => (τ ^ m : ℝ) • (1 : 𝔸) := by
    funext τ
    rw [← map_pow, ← Algebra.algebraMap_eq_smul_one]
  rw [hfun, iteratedDeriv_smul_const (f := fun τ : ℝ => τ ^ m) (by fun_prop) (1 : 𝔸),
    iteratedDeriv_pow, mul_smul, ← Algebra.algebraMap_eq_smul_one, map_pow]

/-- The derivative of order `j < p` recovers the coefficient of `t ^ j` times `j!`. -/
lemma iteratedDeriv_sum_pow_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (T : ℕ → E) (j : ℕ) (hj : j < p) :
    iteratedDeriv j (fun t : ℝ => ∑ k ∈ range p, t ^ k • T k) 0 = (j.factorial : ℝ) • T j := by
  have hpow (k : ℕ) : ContDiffAt ℝ j (fun t : ℝ => t ^ k) 0 := by fun_prop
  rw [iteratedDeriv_fun_sum (I := range p) (fun k _ => by fun_prop)]
  simp only [iteratedDeriv_smul_const (hpow _), iteratedDeriv_fun_pow_zero]
  simp [hj]

/-- A sum of powers of degree below `p` with vector coefficients is `O(t^p)` at zero exactly
when all its coefficients vanish. -/
theorem isBigO_sum_pow_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (T : ℕ → E) :
    (fun t : ℝ => ∑ k ∈ range p, t ^ k • T k) =O[𝓝 (0 : ℝ)] (fun t => t ^ p) ↔
      ∀ j < p, T j = 0 := by
  rw [← isBigO_norm_left, isBigO_norm_iff_iteratedDeriv_lt_eq_zero _ p (by fun_prop)]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [iteratedDeriv_sum_pow_smul_zero p T j hj]
    simp [Nat.factorial_ne_zero]

/-- The `j`-th iterated derivative at `0` of the degree-`< p` polynomial
`τ ↦ ∑_{k < p} T k · τ^k` equals `(j! : ℝ) • T j`: only the `k = j` monomial survives. -/
lemma iteratedDeriv_polynomial_zero [NormedAlgebra ℝ 𝔸]
    (p : ℕ) (T : ℕ → 𝔸) (j : ℕ) (hj : j < p) :
    iteratedDeriv j (fun τ : ℝ => ∑ k ∈ Finset.range p, T k * (τ ^ k : 𝔸)) 0 =
      (Nat.factorial j : ℝ) • T j := by
  simpa only [smul_eq_mul_right, map_pow] using iteratedDeriv_sum_pow_smul_zero p T j hj

/-- A polynomial `Σ_{j < p} T j · τ^j` (coefficients `T j : 𝔸`, degree `< p`) is `O(τ^p)`
at `0` iff all its coefficients vanish (the order-condition cancellation step of the paper's
main theorem, theory.tex:258-264). -/
theorem polynomial_isBigO_iff_coeffs_zero [NormedAlgebra ℝ 𝔸]
    (p : ℕ) (T : ℕ → 𝔸) :
    (fun τ : ℝ => ‖∑ j ∈ Finset.range p, T j * (τ ^ j : 𝔸)‖) =O[𝓝 (0 : ℝ)] (fun τ : ℝ => τ ^ p) ↔
      ∀ j : ℕ, j < p → T j = 0 := by
  simpa only [smul_eq_mul_right, map_pow, isBigO_norm_left] using isBigO_sum_pow_smul_iff p T

end TrotterError
