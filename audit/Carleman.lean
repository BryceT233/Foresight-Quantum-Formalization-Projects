/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Carleman.DampedQuadratic
import FQFP.Carleman.ErrorBounds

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

/-- The closed form solves the initial value problem and the actual polynomial truncation
converges on the entire forward half-line. There are no auxiliary analytic hypotheses. -/
theorem dampedQuadraticError (a b c : ℝ) (h : |a * c| < b) :
    let x := fun t => Real.exp (-b * t) * (a / (1 - a * (c / b * (1 - Real.exp (-b * t)))))
    let xN := fun (N : ℕ) t =>
      carlemanApproximant (fun _ : Unit => c • X () ^ 2 - b • X ()) (fun _ => a) N t ()
    x 0 = a ∧
      (∀ t, 0 ≤ t → HasDerivAt x (c * x t ^ 2 - b * x t) t) ∧
      (∀ N t, 0 ≤ t → |x t - xN N t| ≤ |a| * (|a * c| / b) ^ N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N ≥ max 1 ⌈Real.log (ε / |a|) / Real.log (|a * c| / b)⌉₊,
        ∀ t, 0 ≤ t → |x t - xN N t| ≤ ε) ∧
      TendstoUniformlyOn xN x Filter.atTop (Set.Ici 0) :=
  ⟨Carleman.DampedQuadratic.solution_initial a b c,
    Carleman.DampedQuadratic.solution_hasDerivAt_of_nonneg a b c
      ((abs_nonneg _).trans_lt h) ((le_abs_self _).trans h.le),
    Carleman.DampedQuadratic.abs_solution_sub_carlemanApproximant_le a b c h,
    Carleman.DampedQuadratic.abs_solution_sub_carlemanApproximant_le_of_order a b c h,
    Carleman.DampedQuadratic.tendstoUniformlyOn_carlemanApproximant a b c h⟩

/-- On the pole-free forward half-line the negative endpoint is included. The positive
endpoint has a regular solution, yet the truncations fail to converge uniformly. -/
theorem dampedQuadraticRange (a b c : ℝ) (hb : 0 < b) (h : a * c ≤ b) :
    TendstoUniformlyOn
      (fun N t =>
        carlemanApproximant (fun _ : Unit => c • X () ^ 2 - b • X ()) (fun _ => a) N t ())
      (fun t => Real.exp (-b * t) * (a / (1 - a * (c / b * (1 - Real.exp (-b * t))))))
      Filter.atTop (Set.Ici 0) ↔ -b ≤ a * c ∧ a * c < b :=
  Carleman.DampedQuadratic.tendstoUniformlyOn_carlemanApproximant_iff a b c hb h

end FQFP.Audit
