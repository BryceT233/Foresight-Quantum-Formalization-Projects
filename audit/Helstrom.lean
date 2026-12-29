/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Measurement.HypothesisTesting.Helstrom

/-! # Check the normalization and attainability of binary discrimination bounds -/

open Qudit

namespace FQFP.Audit

variable {H : Qudit}

/-- Nielsen and Chuang, Theorem 9.1, allowing any finite outcome type. -/
theorem measuredTraceDistance (ρ σ : Density H) :
    IsGreatest {d : ℝ | ∃ (ι : Type) (_ : Fintype ι) (M : POVM H ι),
      d = (∑ i, |M.probability ρ i - M.probability σ i|) / 2} (ρ.traceDistance σ) := by
  obtain ⟨n, M, h⟩ := (ρ.isGreatest_measuredTraceDistance σ).1
  refine ⟨⟨Fin n, inferInstance, M, h.symm⟩, ?_⟩
  rintro _ ⟨ι, _, N, rfl⟩
  exact N.sum_abs_probability_sub_div_two_le_traceDistance ρ σ

/-- At equal prior the best success and smallest sum of errors use the same distance. -/
theorem equalPriorDiscrimination (ρ σ : Density H) :
    IsGreatest (Set.range fun M : POVM H (Fin 2) =>
      (M.probability ρ 0 + M.probability σ 1) / 2) ((1 + ρ.traceDistance σ) / 2) ∧
    IsLeast (Set.range fun ε : unitInterval => ε.val + (ρ.optimalTypeIIError ε {σ}).val)
      (1 - ρ.traceDistance σ) := by
  refine ⟨⟨?_, ?_⟩, ρ.isLeast_add_optimalTypeIIError σ⟩
  · obtain ⟨M, _, h⟩ := ρ.exists_projective_probability_sub_eq_traceDistance σ
    refine ⟨M, ?_⟩
    have hs := M.sum_probability σ
    rw [Fin.sum_univ_two] at hs
    linarith
  · rintro _ ⟨M, rfl⟩
    have hs := M.sum_probability σ
    rw [Fin.sum_univ_two] at hs
    linarith [(le_abs_self _).trans (M.abs_probability_sub_le_traceDistance ρ σ 0)]

/-- Check complementary success and error for every prior, including both endpoints. -/
theorem helstromDiscrimination (ρ σ : Density H) (p : unitInterval) :
    let q := 1 - p.val
    let D := LinearMap.traceNorm ((p.val : ℂ) • ρ.op - (q : ℂ) • σ.op)
    let success := fun M : POVM H (Fin 2) => p.val * M.probability ρ 0 + q * M.probability σ 1
    (∃ M : POVM H (Fin 2), (∀ i, IsStarProjection (M.op i)) ∧ success M = (1 + D) / 2) ∧
    (∀ M, success M ≤ (1 + D) / 2) ∧
    IsLeast (Set.range fun ε : unitInterval =>
      p.val * ε.val + q * (ρ.optimalTypeIIError ε {σ}).val) ((1 - D) / 2) := by
  have hp : p.val + (1 - p.val) = 1 := by ring
  refine ⟨?_, fun M => ?_, ?_⟩
  · simpa only [hp] using ρ.exists_projective_weightedSuccess_eq σ p.val (1 - p.val)
  · simpa only [hp] using M.weightedSuccess_le ρ σ p.val (1 - p.val)
  · simpa only [hp] using
      ρ.isLeast_weighted_optimalTypeIIError σ p.val (1 - p.val) (sub_nonneg.mpr p.property.2)

end FQFP.Audit
