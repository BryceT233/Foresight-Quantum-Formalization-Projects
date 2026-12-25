/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.BornLaw
public import FQFP.CQM.Qudit.Classical.Distribution

/-! # Random choice of a measurement with a recorded label -/

@[expose] public noncomputable section

open scoped ComplexOrder
open Convexity MeasureTheory

namespace Qudit.POVM

variable {H : Qudit} {ι α : Type*} [Fintype ι] [Fintype α]
  (p : StdSimplex ℝ ι) (M : ι → POVM H α)

/-- First draw a label, then measure in the corresponding POVM. Keep both outcomes. -/
def randomized : POVM H (ι × α) where
  op a := p.weights a.1 • (M a.1).op a.2
  positive a := by
    rw [← Complex.coe_smul]
    exact ((M _).positive _).smul_of_nonneg (by exact_mod_cast p.weights_nonneg a.1)
  sum_op := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.smul_sum, sum_op]
    rw [← Finset.sum_smul, p.total_of_fintype, one_smul]

theorem probability_randomized (ρ : Density H) (i : ι) (x : α) :
    (randomized p M).probability ρ (i, x) = p.weights i * (M i).probability ρ x :=
  ρ.expectation_smul _ _

/-- Average the conditional Born means over the chosen settings. -/
theorem integral_randomized [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ρ : Density H) (f : ι × α → ℝ) :
    ∫ a, f a ∂((randomized p M).bornPMF ρ).toMeasure =
      ∑ i, p.weights i * ∑ x, f (i, x) * (M i).probability ρ x := by
  rw [integral_bornPMF, Fintype.sum_prod_type]
  simp_rw [probability_randomized, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Qudit.POVM
