/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.RealScalar
public import FQFP.Analysis.ODE.TimeOrderedExp
public import FQFP.Analysis.Calculus.IteratedDeriv.Asymptotics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher derivatives and comparison of time-ordered evolution

Smoothness and power-order comparison depend on evolution itself, not on product formulas.

## Main results

* `TrotterError.contDiff_timeOrderedExp_of_contDiff`.
* `TrotterError.iteratedDeriv_timeOrderedExp_succ`.
* `TrotterError.timeOrderedExp_iteratedDeriv_eq_iff`.
* `TrotterError.orderCond_exp_iff`.
-/

@[expose] public section

open scoped RealScalar

namespace TrotterError

open NormedSpace Asymptotics Finset
open scoped Topology BigOperators ContDiff algebraMap

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- For smooth `H`, the solution `t ↦ exp_T(∫₀ᵗ H)` is smooth. -/
lemma contDiff_timeOrderedExp_of_contDiff
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (H : ℝ → 𝔸) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun t => timeOrderedExp H 0 t) := by
  let U := timeOrderedExp H 0
  have hd (t : ℝ) : HasDerivAt U (H t * U t) t := timeOrderedExp_hasDerivAt H hH.continuous 0 t
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_timeOrderedExp H hH.continuous 0)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := n)).mpr ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    rw [show deriv U = H * U from funext fun t => (hd t).deriv]
    exact (contDiff_infty.mp hH n).mul ih

/-- The recurrence for iterated derivatives of `t ↦ exp_T(∫₀ᵗ H)` at `0`: the `(j+1)`-st
iterated derivative is `iteratedDeriv j H 0` plus terms built from strictly lower derivatives of
`H` and lower iterated derivatives of the time-ordered exponential. -/
lemma iteratedDeriv_timeOrderedExp_succ
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (H : ℝ → 𝔸) (hH : ContDiff ℝ ∞ H) (j : ℕ) :
    iteratedDeriv (j + 1) (fun t => timeOrderedExp H 0 t) 0 =
      (∑ i ∈ Finset.range j, (j.choose i : 𝔸) * iteratedDeriv i H 0 *
        iteratedDeriv (j - i) (fun t => timeOrderedExp H 0 t) 0) + iteratedDeriv j H 0 := by
  let U := timeOrderedExp H 0
  have hU := contDiff_timeOrderedExp_of_contDiff H hH
  have hd : deriv U = H * U := funext fun t => (timeOrderedExp_hasDerivAt H hH.continuous 0 t).deriv
  change iteratedDeriv (j + 1) U 0 = _
  rw [iteratedDeriv_succ', hd, iteratedDeriv_mul (contDiff_infty.mp hH j).contDiffAt
    (contDiff_infty.mp hU j).contDiffAt, Finset.sum_range_succ]
  simp [timeOrderedExp_initial]

/-- The derivative-comparison heart of the exponentiation rule: the generators agree to order
`p - 1` (all iterated derivatives of order `< p` coincide at `0`) iff the associated time-ordered
exponentials agree to order `p` (all iterated derivatives of order `≤ p` coincide at `0`). -/
lemma timeOrderedExp_iteratedDeriv_eq_iff
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (F G : ℝ → 𝔸) (p : ℕ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    (∀ j, j < p → iteratedDeriv j F 0 = iteratedDeriv j G 0) ↔
      (∀ j, j ≤ p → iteratedDeriv j (fun t => timeOrderedExp F 0 t) 0 =
        iteratedDeriv j (fun t => timeOrderedExp G 0 t) 0) := by
  simp only [← Nat.lt_succ_iff]
  induction p with
  | zero => simp [timeOrderedExp_initial]
  | succ p ih =>
    rw [Nat.forall_lt_succ_right (n := p), Nat.forall_lt_succ_right (n := p + 1), ← ih]
    refine and_congr_right fun hgen => ?_
    have hevol := ih.mp hgen
    let lower (H : ℝ → 𝔸) := ∑ i ∈ Finset.range p, (p.choose i : 𝔸) * iteratedDeriv i H 0 *
      iteratedDeriv (p - i) (timeOrderedExp H 0) 0
    have hsum : lower F = lower G := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hgen i (Finset.mem_range.mp hi), hevol (p - i) (by lia)]
    rw [iteratedDeriv_timeOrderedExp_succ F hF, iteratedDeriv_timeOrderedExp_succ G hG]
    change _ ↔ lower F + _ = lower G + _
    rw [hsum, add_right_inj]

/-- Exponentiation rule (order.tex:84): `F = G + O(τ^p)` iff
`exp_T(∫₀ᵗ F) = exp_T(∫₀ᵗ G) + O(t^{p+1})`. -/
theorem orderCond_exp_iff [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (F G : ℝ → 𝔸) (p : ℕ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    (fun τ => ‖F τ - G τ‖) =O[𝓝 (0 : ℝ)] (fun τ => τ ^ p) ↔
      (fun t => ‖timeOrderedExp F 0 t - timeOrderedExp G 0 t‖) =O[𝓝 (0 : ℝ)]
        (fun t => t ^ (p + 1)) := by
  rw [isBigO_norm_sub_iff_iteratedDeriv_eq p hF hG,
    isBigO_norm_sub_iff_iteratedDeriv_eq (p + 1) (contDiff_timeOrderedExp_of_contDiff F hF)
      (contDiff_timeOrderedExp_of_contDiff G hG)]
  simpa only [Nat.lt_succ_iff] using timeOrderedExp_iteratedDeriv_eq_iff F G p hF hG

end TrotterError
