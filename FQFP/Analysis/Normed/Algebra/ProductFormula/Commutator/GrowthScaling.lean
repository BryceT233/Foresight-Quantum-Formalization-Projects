/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Basic
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Growth

/-!
# Commutator scaling from pair sums and growth

The first-order sum counts each unordered pair twice. Each extra bracket contributes
one sum over the outer generator, with its action controlled by the filtration degree.
-/

@[expose] public section

namespace TrotterError

open Finset
attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] {m : ℕ}

/-- The order-one commutator coefficient is twice the unordered pair sum. -/
lemma αComm_one (X : Fin m → A) : αComm 1 X = 2 * pairCommutatorNormSum X := by
  rw [αComm, ← (finTwoArrowEquiv (Fin m)).symm.sum_comp, Fintype.sum_prod_type]
  exact sum_norm_lie_eq_two_mul_pairCommutatorNormSum X

variable [NormedAlgebra ℂ A]

/-- Each new outer bracket contributes one generator sum and one growth factor. -/
lemma IsCommutatorGrowthBound.αComm_succ_le {X : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound X K) (p : ℕ) :
    αComm (p + 1) X ≤ m * ((p + 1 : ℕ) * (2 * K)) * αComm p X := by
  rw [αComm, ← (Fin.snocEquiv (fun _ : Fin (p + 1 + 1) ↦ Fin m)).sum_comp,
    Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin m, ∑ γ : Fin (p + 1) → Fin m,
        ((p + 1 : ℕ) : ℝ) * (2 * K) * ‖nestedComm (X ∘ γ)‖ := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun γ _ ↦ ?_
      let f : Fin (p + 1 + 1) → Fin m := Fin.snoc γ i
      change ‖⁅X (f (Fin.last (p + 1))), nestedComm (X ∘ (f ∘ Fin.castSucc))⁆‖ ≤ _
      simp only [f, Fin.snoc_last, Fin.snoc_comp_castSucc]
      exact hK.norm_lie_generator_le i (Nat.succ_pos p) (nestedComm_mem_commutatorFiltration X γ)
    _ = _ := by simp [← mul_sum, αComm, mul_assoc]

/-- After the innermost pair, each remaining index contributes a factor of `2 m K`
and the degree factors multiply to `(p + 1)!`. -/
lemma IsCommutatorGrowthBound.αComm_le {X : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound X K) (p : ℕ) :
    αComm (p + 1) X ≤ (p + 1).factorial * (2 * m * K) ^ p * (2 * pairCommutatorNormSum X) := by
  induction p with
  | zero => simp [αComm_one]
  | succ p ih =>
      refine (hK.αComm_succ_le (p + 1)).trans ?_
      refine (mul_le_mul_of_nonneg_left ih (by positivity [hK.1])).trans_eq ?_
      rw [Nat.factorial_succ (p + 1), Nat.cast_mul, pow_succ]
      ring

/-- For double commutators only the outer generator contributes a factor of the arity. -/
lemma αComm_two_le (X : Fin m → A) :
    αComm 2 X ≤ 2 * m * (4 * pairCommutatorNormSum X * commutatorGrowth X) := by
  refine ((isCommutatorGrowthBound_commutatorGrowth X).αComm_le 1).trans_eq ?_
  norm_num [Nat.factorial]
  ring

end TrotterError
