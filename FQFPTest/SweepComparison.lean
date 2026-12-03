/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Cell
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.CellMatching
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.GrowthComparison
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.GrowthTransport
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.NormComparison
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.WordBound
import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.ZeroGrowth
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sweep comparison checks

The two matrix units detect both the commutator sign and the order of the half steps.
The finite comparison polynomial checks the powers and indices at the first two orders.
-/

open FQFP TrotterError
attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ
private def e : M := !![0, 1; 0, 0]
private def f : M := !![0, 0; 1, 0]

example : expListLogCoeff ((strangClockStages (-1) [e, f]).map Prod.snd) 3 =
    !![0, 1 / 12; -(1 / 6), 0] := by
  rw [expListLogCoeff_physicalStages_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [strangCubicTerm, symmetricBchCubicLieTerm, Ring.lie_def, e, f,
      Matrix.mul_apply, Fin.sum_univ_two]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

example (H : List A) (s δ : ℂ) : sweepComparisonGenerator H 2 s δ =
    sweepDensity s • H.sum + δ ^ 2 • (sweepCorrection H 3).val s := by
  simp [sweepComparisonGenerator]

example (H : List A) (s δ : ℂ) : sweepComparisonGenerator H 3 s δ =
    sweepDensity s • H.sum + (δ ^ 2 • (sweepCorrection H 3).val s +
      δ ^ 4 • (sweepCorrection H 5).val s) := by
  simp [sweepComparisonGenerator, Finset.sum_range_succ]

example (i j : Fin 2) (z : ℂ) : sweepWordCoefficient 2 5 [i, j] z = 0 := by
  apply sweepWordCoefficient_eq_zero_of_notMem
  intro hw
  have hh := (length_mem_sweepPhysicalWords hw).1
  simp at hh

open Asymptotics
open scoped Topology
attribute [local instance] clockRealAlgebra

example [NormOneClass A] (H : Fin 2 → A) (s : ℝ) :
    (fun h : ℝ ↦ suzuki2 H (sweepTime (s + h) - sweepTime s) -
      sweepComparisonCell (List.ofFn H) 2 s h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
  suzuki2_sub_sweepComparisonCell_isBigO H 2 s

#print axioms coeff_formalExp_strangClockLogTrunc
#print axioms sweepStageProduct_eq_suzuki2
#print axioms sweepCorrection_three
#print axioms sum_sweepCorrectionRows
#print axioms sum_diskNorm_sweepCorrectionRows_le
#print axioms sweepComparisonCell_mem_unitary
#print axioms sweepComparisonCell_singleton
#print axioms suzuki2_sub_sweepComparisonCell_isBigO
#print axioms sum_sweepWordCoefficient
#print axioms length_mem_sweepPhysicalWords
#print axioms sum_clockDiskSup_sweepWordCoefficient_le_choose
#print axioms sum_sweepWordCoefficient_hamiltonian

example [StarRing A] (H : List A) (q : ℕ) (δ : ℂ) :
    sweepFullEvolution H q ((-δ) ^ 2) * star (NormedSpace.exp H.sum) =
      sweepRelativeEvolution H q (δ ^ 2) := by simp [sweepRelativeEvolution]

#print axioms differentiable_sweepRelativeEvolution
#print axioms sweepRelativeEvolution_zero
#print axioms sweepFullEvolution_mem_unitary
#print axioms norm_sub_le_of_analytic_speed
#print axioms norm_infiniteSweep_sub_sweepFullEvolution_le_hamiltonian_of_norm
#print axioms infiniteSweep_eq_sweepFullEvolution_of_growth_zero
#print axioms norm_conj_sweepStepInsertion_le
#print axioms deriv_sweepComplexCell_mul_reverse
#print axioms norm_deriv_complexStrang_mul_neg_sub_le
#print axioms norm_infiniteSweep_sub_sweepFullEvolution_le_hamiltonian

attribute [local instance] sweepCellRealAlgebra

example [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] (H : Fin 2 → A)
    (hH : ∀ i, star (H i) = H i) (hJ : commutatorGrowth H ≤ sweepGrowthThreshold) :
    let r := sweepUniformRadius 2 / 2
    let h := div_pos (sweepUniformRadius_pos 2) (by norm_num : (0 : ℝ) < 2)
    ‖(infiniteSweep ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) r h : A) -
      sweepFullEvolution (List.ofFn ((-Complex.I) • H)) 2 ((r : ℂ) ^ 2)‖ ≤
      sweepUniformConstant 2 * pairCommutatorNormSum H * commutatorGrowth H * r ^ 2 / 5 := by
  have hr := div_pos (sweepUniformRadius_pos 2) (by norm_num : (0 : ℝ) < 2)
  have hh := norm_infiniteSweep_sub_sweepFullEvolution_le_hamiltonian H hH
    (q := 2) (by decide) (.inr hJ) hr (by norm_num)
  norm_num [div_self hr.ne'] at hh ⊢
  exact hh
