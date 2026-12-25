/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.POVM
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # The finite probability law of a POVM -/

@[expose] public noncomputable section

open MeasureTheory

namespace Qudit.POVM

variable {H : Qudit} {ι : Type*} [Fintype ι] (M : POVM H ι) (ρ : Density H)

/-- The discrete law of a single measurement. -/
def bornPMF : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (M.probability ρ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => M.probability_nonneg ρ i),
      M.sum_probability, ENNReal.ofReal_one])

theorem integral_bornPMF [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : ι → ℝ) :
    ∫ i, f i ∂(M.bornPMF ρ).toMeasure = ∑ i, f i * M.probability ρ i := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [bornPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (M.probability_nonneg ρ i),
      smul_eq_mul, mul_comm]

end Qudit.POVM
