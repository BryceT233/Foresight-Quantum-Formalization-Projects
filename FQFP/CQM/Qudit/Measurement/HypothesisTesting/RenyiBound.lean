/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa, Rodolfo R. Soldati
-/

/-
leanprover-community/physlib @ 101e93cf91f0304f5ab9bfbfdec6cebcc031f7cd
QuantumInfo/ResourceTheory/HypothesisTesting.lean: the single-alternative Rényi converse bound.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.MeasurePrepare
public import FQFP.CQM.Qudit.Entropy.DataProcessing
public import FQFP.CQM.Qudit.Measurement.HypothesisTesting.Attainment
public import FQFP.CQM.Qudit.Measurement.HypothesisTesting.RelativeEntropy
import FQFP.CQM.Qudit.Channel.Process.Classical

/-!
# A Rényi bound on quantum hypothesis testing

Recording a finite POVM in a classical register bounds the classical Rényi sum by the
sandwiched trace functional. For a binary test, keeping only the acceptance term gives
a finite-block upper bound on the negative logarithm of the type II error.
-/

@[expose] public noncomputable section

namespace Qudit.POVM

/-- Data processing for a finite measurement, including outcomes of zero probability.
The register encoding is immaterial to the classical Rényi sum. -/
theorem renyiSum_le_sandwichedTraceFunctional {H : Qudit} {ι : Type*}
    [Fintype ι] (M : POVM H ι) (ρ σ : Density H) {α : ℝ} (hα : 1 < α)
    (h : ρ.AbsolutelyContinuous σ) :
    ∑ i, M.probability ρ i ^ α * M.probability σ i ^ (1 - α) ≤
      ρ.sandwichedTraceFunctional σ α := by
  let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  have hs := (M.outcomeChannel b).sandwichedTraceFunctional_map_le ρ σ hα h
  rwa [Density.sandwichedTraceFunctional_eq_rpow_sum_of_common_eigenbasis _ _ hα b
    (M.probability ρ) (M.probability σ) (M.map_outcomeChannel_apply_basis b ρ)
    (M.map_outcomeChannel_apply_basis b σ) (M.probability_nonneg ρ) (M.probability_nonneg σ)] at hs

end Qudit.POVM

namespace Qudit.Density

variable {H : Qudit}

private def testPOVM (T : Set.Icc (0 : Operator H) 1) : POVM H (Fin 2) where
  op := ![T.val, 1 - T.val]
  positive i := by
    fin_cases i
    · exact LinearMap.nonneg_iff_isPositive.mp T.property.1
    · exact LinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr T.property.2)
  sum_op := by simp [Fin.sum_univ_two]

private lemma acceptance_rpow_le_sandwichedTraceFunctional (ρ σ : Density H)
    (T : Set.Icc (0 : Operator H) 1) {α : ℝ} (hα : 1 < α) (h : ρ.AbsolutelyContinuous σ) :
    ρ.expectation T ^ α * σ.expectation T ^ (1 - α) ≤ ρ.sandwichedTraceFunctional σ α := by
  let M := testPOVM T
  refine le_trans ?_ (M.renyiSum_le_sandwichedTraceFunctional ρ σ hα h)
  exact Finset.single_le_sum (f := fun i => M.probability ρ i ^ α * M.probability σ i ^ (1 - α))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (M.probability_nonneg ρ i) _)
      (Real.rpow_nonneg (M.probability_nonneg σ i) _)) (Finset.mem_univ 0)

/-- For a supported singleton alternative, the negative log of the optimal type II error is
at most the sandwiched Rényi divergence plus the correction for the type I error budget. -/
theorem neg_log_optimalTypeIIError_singleton_le_sandwichedRenyi (ρ σ : Density H)
    (ε : unitInterval) (hε : ε < 1) (α : Set.Ioi (1 : ℝ)) (h : ρ.AbsolutelyContinuous σ) :
    -Real.log (ρ.optimalTypeIIError ε {σ}) ≤
      (ρ.sandwichedRenyiRelativeEntropy σ α).toReal +
        (α.val / (α.val - 1)) * (-Real.log (1 - ε.val)) := by
  obtain ⟨T, hT, hmin⟩ := ρ.exists_test_attaining_optimalTypeIIError ε {σ}
  rw [expectation_sub, expectation_one] at hT
  rw [worstCaseTypeIIError_singleton] at hmin
  have hp : ρ.expectation T = 1 - ε.val := by linarith
  have hq : σ.expectation T = (ρ.optimalTypeIIError ε {σ} : ℝ) := congrArg Subtype.val hmin
  have hp₀ : 0 < 1 - ε.val := sub_pos.mpr (unitInterval.coe_lt_one.mpr hε)
  have hq₀ : 0 < σ.expectation T := by
    rw [hq]
    exact ρ.optimalTypeIIError_pos_of_absolutelyContinuous hε (Set.mem_singleton _) h
  have hα := α.property
  have hl := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos (hp ▸ hp₀) _) (Real.rpow_pos_of_pos hq₀ _))
    (acceptance_rpow_le_sandwichedTraceFunctional ρ σ T hα h)
  rw [Real.log_mul (Real.rpow_pos_of_pos (hp ▸ hp₀) _).ne'
    (Real.rpow_pos_of_pos hq₀ _).ne', Real.log_rpow (hp ▸ hp₀), Real.log_rpow hq₀, hp] at hl
  rw [toReal_sandwichedRenyiRelativeEntropy ρ σ α h, ← hq, div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ (sub_pos.mpr hα)).mpr
  linarith

end Qudit.Density
