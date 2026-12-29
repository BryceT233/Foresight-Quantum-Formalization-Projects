/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Helstrom
public import FQFP.CQM.Qudit.Measurement.HypothesisTesting.Attainment
public import FQFP.CQM.Qudit.Measurement.Binary

/-! # Bayes risk on the optimal testing curve

Varying the allowed type I error recovers the optimal weighted error of binary discrimination.
The test for the null state is the effect for outcome zero of the binary measurement.
-/

@[expose] public noncomputable section

namespace Qudit.Density

variable {H : Qudit}

/-- Minimum weighted sum of the two errors on the optimal testing curve. Only the weight
of the second error needs to be nonnegative because a test can exhaust the first budget. -/
theorem isLeast_weighted_optimalTypeIIError (ρ σ : Density H) (p q : ℝ) (hq : 0 ≤ q) :
    IsLeast (Set.range fun ε : unitInterval => p * ε.val + q * (ρ.optimalTypeIIError ε {σ}).val)
      ((p + q - LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op)) / 2) := by
  have lower (ε : unitInterval) :
      (p + q - LinearMap.traceNorm ((p : ℂ) • ρ.op - (q : ℂ) • σ.op)) / 2 ≤
        p * ε.val + q * (ρ.optimalTypeIIError ε {σ}).val := by
    obtain ⟨T, hε, hT⟩ := ρ.exists_test_attaining_optimalTypeIIError ε {σ}
    rw [worstCaseTypeIIError_singleton] at hT
    have hβ : σ.expectation T.val = (ρ.optimalTypeIIError ε {σ}).val := congrArg Subtype.val hT
    have h := (POVM.binary T).weightedSuccess_le ρ σ p q
    change p * ρ.expectation T.val + q * σ.expectation (1 - T.val) ≤ _ at h
    rw [expectation_sub, expectation_one] at hε h
    rw [← hε, ← hβ]
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨M, _, hM⟩ := ρ.exists_projective_weightedSuccess_eq σ p q
    let T : Set.Icc (0 : Operator H) 1 := ⟨M.op 0, M.op_nonneg 0, M.op_le_one 0⟩
    let ε : unitInterval :=
      ⟨M.probability ρ 1, M.probability_nonneg ρ 1, M.probability_le_one ρ 1⟩
    have hρ := M.sum_probability ρ
    have hσ := M.sum_probability σ
    rw [Fin.sum_univ_two] at hρ hσ
    have hε : ρ.expectation (1 - T.val) = ε.val := by
      rw [expectation_sub, expectation_one]
      exact sub_eq_of_eq_add' hρ.symm
    have hβ := ρ.optimalTypeIIError_le ε {σ} T hε.le
    rw [worstCaseTypeIIError_singleton] at hβ
    change (ρ.optimalTypeIIError ε {σ}).val ≤ M.probability σ 0 at hβ
    refine ⟨ε, le_antisymm ?_ (lower ε)⟩
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hβ hq)).trans
    change p * M.probability ρ 1 + q * M.probability σ 0 ≤ _
    linarith only [hM, congrArg (p * ·) hρ, congrArg (q * ·) hσ]
  · rintro _ ⟨ε, rfl⟩
    exact lower ε

/-- The smallest sum of the two testing errors is one minus trace distance. -/
theorem isLeast_add_optimalTypeIIError (ρ σ : Density H) :
    IsLeast (Set.range fun ε : unitInterval => ε.val + (ρ.optimalTypeIIError ε {σ}).val)
      (1 - ρ.traceDistance σ) := by
  have h := ρ.isLeast_weighted_optimalTypeIIError σ 1 1 zero_le_one
  simp only [one_mul, Complex.ofReal_one, one_smul, ← two_mul_traceDistance] at h
  convert h using 1
  ring

end Qudit.Density
