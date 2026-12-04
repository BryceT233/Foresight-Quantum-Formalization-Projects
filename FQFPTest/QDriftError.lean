/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.QDrift

/-!
# qDRIFT error bounds through the public channel interface
-/

open CategoryTheory MonoidalCategory Qudit Qudit.QuantumChannel

noncomputable section

private def strengths : Fin 2 → ℝ := ![1, 3]

private lemma nonneg_strengths (i) : 0 ≤ strengths i := by
  fin_cases i <;> norm_num [strengths]

private lemma sum_strengths : ∑ i, strengths i = 4 := by
  norm_num [Fin.sum_univ_two, strengths]

private lemma pos_sum_strengths : 0 < ∑ i, strengths i := by rw [sum_strengths]; norm_num

variable {H : Qudit} (K : Fin 2 → selfAdjoint (Operator H)) (hK : ∀ i, ‖(K i).val‖ ≤ 1)

-- The full-time theorem at one step gives the half-norm constant even for negative time.
example :
    ((qDriftStep K strengths nonneg_strengths pos_sum_strengths (-1 / 8)).toSuperoperator -
      (ofUnitary (hamiltonianRotation (∑ i, strengths i • K i) (-1 / 8))).toSuperoperator
      ).diamondNorm / 2 ≤ 1 / 2 := by
  have h := half_diamondNorm_qDriftStep_pow_sub_le K strengths nonneg_strengths
    pos_sum_strengths hK (-1 / 8) (n := 1) (by decide)
  simp only [Nat.cast_one, div_one, pow_one] at h
  exact h.trans_eq (by rw [sum_strengths]; norm_num)

-- Three independent steps and an arbitrary joint operator, without a positivity assumption.
example (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm (((qDriftStep K strengths nonneg_strengths pos_sum_strengths
      (1 / 24)).toSuperoperator ^ 3).amplify R X -
      (ofUnitary (hamiltonianRotation (∑ i, strengths i • K i) (1 / 8))).toSuperoperator.amplify
        R X) ≤ 1 / 3 * LinearMap.traceNorm X := by
  have h := traceNorm_amplify_qDriftStep_pow_sub_le K strengths nonneg_strengths pos_sum_strengths
    hK (1 / 8) (n := 3) (by decide) R X
  rw [show (1 / 8 : ℝ) / (3 : ℕ) = 1 / 24 by norm_num] at h
  refine h.trans_eq (congrArg (· * LinearMap.traceNorm X) ?_)
  rw [sum_strengths]
  norm_num

-- No physical evolution gives identical event probabilities for every positive step count.
example {κ : Type*} [Fintype κ] (M : POVM H κ) (S : Finset κ)
    (ρ : Density H) {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ S, M.probability (((qDriftStep K strengths nonneg_strengths
      pos_sum_strengths 0).map^[n]) ρ) k) =
      ∑ k ∈ S, M.probability
        ((ofUnitary (hamiltonianRotation (∑ i, strengths i • K i) 0)).map ρ) k := by
  have h := abs_sum_probability_qDriftStep_iterate_sub_le K strengths nonneg_strengths
    pos_sum_strengths hK M S 0 hn ρ
  simpa only [zero_div, mul_zero, zero_pow (by decide : 2 ≠ 0), abs_nonpos_iff, sub_eq_zero] using h

#print axioms Qudit.traceNorm_amplify_qDriftStep_pow_sub_le
#print axioms Qudit.half_diamondNorm_qDriftStep_pow_sub_le_exp
#print axioms Qudit.abs_sum_probability_qDriftStep_iterate_sub_le
