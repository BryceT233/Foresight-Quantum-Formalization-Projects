/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Carleman.ErrorBounds
import FQFP.Carleman.ScalarQuadratic

/-! # Regression checks for Carleman truncation in FQFP -/

open MvPolynomial Carleman.ScalarQuadratic

namespace FQFP.Audit

/-- For `x' = x²` with `x(0) = a`, both endpoints and order zero are included.
The exact signed remainder and its uniform bound need only the scalar data. -/
theorem scalarQuadraticError (a T : ℝ) (hq : |a| * T < 1) (N : ℕ) (t : ℝ) (ht : |t| ≤ T) :
    let e := a / (1 - a * t) - carlemanApproximant (fun _ => X () ^ 2) (fun _ => a) N t ()
    e = a * (a * t) ^ N / (1 - a * t) ∧ |e| ≤ |a| * (|a| * T) ^ N / (1 - |a| * T) := by
  have hi : t ∈ Set.Icc (-T) T := abs_le.mp ht
  have hd := one_sub_mul_pos_of_mem_Icc a T t hq hi
  exact ⟨solution_sub_carlemanApproximant a N t hd.ne',
    abs_solution_sub_carlemanApproximant_le a T ((abs_nonneg t).trans ht) hq N t hi⟩

/-- In the general polynomial model the generator and discarded residual bounds
are hypotheses. Recovering coordinates from the chosen basis costs a factor of one. -/
theorem carlemanStateError {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (F : σ → MvPolynomial σ ℝ) (x : ℝ → σ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (B : Module.Basis ι ℝ (truncTotal σ ℝ (N + 1)).range)
    (κ : σ → ι) (hB : ∀ i, (B (κ i) : MvPolynomial σ ℝ) = X i)
    (T K ε : ℝ) (hε : 0 ≤ ε)
    (hx : ∀ s ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun u => x u i) (aeval (x s) (F i)) s)
    (hK : ‖LinearMap.toContinuousLinearMap (carlemanGeneratorMatrix F N B).mulVecLin‖ ≤ K)
    (hr : ∀ s ∈ Set.Ico 0 T, ‖fun i => carlemanLiftedResidual F (x s) N (B i)‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ‖x t - carlemanApproximant F (x 0) N t‖ ≤ ε * t * Real.exp (K * t) :=
  norm_sub_carlemanApproximant_le_mul_exp_of_basis_contains_X
    F (x 0) x N hN B κ hB T K ε rfl hx hK hε hr t ht

end FQFP.Audit
