/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa, Rodolfo R. Soldati
-/

/-
leanprover-community/physlib @ 75b21373e4186e9ba004fcd09d7dc6b23001565c
QuantumInfo/ResourceTheory/HypothesisTesting.lean: negative log of the optimal type II error,
comparison with singleton alternatives, and data processing.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Classical.NegLog
public import FQFP.CQM.Qudit.Measurement.HypothesisTesting

/-!
# Hypothesis-testing relative entropy

The divergence in nats is the negative logarithm of the optimal type II error.
At zero error it is infinite. Its variational formula maximizes over feasible tests
the least information value among the alternatives.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Qudit

variable {H K : Qudit}

namespace Density

/-- The negative log of the optimal type II error in nats, with infinity for zero error. -/
def hypothesisTestingRelativeEntropy (ρ : Density H) (ε : unitInterval) (S : Set (Density H)) :
    ℝ≥0∞ := unitInterval.negLog (ρ.optimalTypeIIError ε S)

/-- For a positive optimal type II error the hypothesis-testing divergence is finite. -/
lemma hypothesisTestingRelativeEntropy_eq_of_pos (ρ : Density H) (ε : unitInterval)
    (S : Set (Density H)) (h : 0 < ρ.optimalTypeIIError ε S) :
    ρ.hypothesisTestingRelativeEntropy ε S =
      ENNReal.ofReal (-Real.log (ρ.optimalTypeIIError ε S)) :=
  unitInterval.negLog_of_ne_zero h.ne'

/-- Infinite divergence characterizes vanishing optimal type II error. -/
@[simp] theorem hypothesisTestingRelativeEntropy_eq_top_iff (ρ : Density H) (ε : unitInterval)
    (S : Set (Density H)) : ρ.hypothesisTestingRelativeEntropy ε S = ∞ ↔
      ρ.optimalTypeIIError ε S = 0 := unitInterval.negLog_eq_top_iff

/-- Enlarging the alternative set cannot increase the testing divergence. -/
lemma hypothesisTestingRelativeEntropy_antitone (ρ : Density H) (ε : unitInterval) :
    Antitone (ρ.hypothesisTestingRelativeEntropy ε) :=
  unitInterval.strictAnti_negLog.antitone.comp_monotone (ρ.optimalTypeIIError_mono ε)

/-- Increasing the type I error budget can only increase the testing divergence. -/
theorem hypothesisTestingRelativeEntropy_mono_budget (ρ : Density H) (S : Set (Density H)) :
    Monotone (fun ε => ρ.hypothesisTestingRelativeEntropy ε S) :=
  unitInterval.strictAnti_negLog.antitone.comp (ρ.optimalTypeIIError_antitone S)

/-- At unit budget one may reject with certainty, yielding infinite divergence. -/
@[simp] theorem hypothesisTestingRelativeEntropy_one (ρ : Density H) (S : Set (Density H)) :
    ρ.hypothesisTestingRelativeEntropy 1 S = ∞ := by
  apply (ρ.hypothesisTestingRelativeEntropy_eq_top_iff 1 S).mpr
  simpa using ρ.optimalTypeIIError_le_one_sub 1 S

/-- The divergence is the supremum of the worst-case information over feasible tests. -/
theorem hypothesisTestingRelativeEntropy_eq_iSup_iInf (ρ : Density H) (ε : unitInterval)
    (S : Set (Density H)) :
    ρ.hypothesisTestingRelativeEntropy ε S =
      ⨆ T : {T : Set.Icc (0 : Operator H) 1 // ρ.expectation (1 - T.val) ≤ ε},
        ⨅ σ ∈ S, unitInterval.negLog ⟨σ.expectation T.val,
          σ.expectation_mem_Icc T.val.property.1 T.val.property.2⟩ := by
  simp only [hypothesisTestingRelativeEntropy, optimalTypeIIError, worstCaseTypeIIError,
    unitInterval.negLog_iInf, unitInterval.negLog_iSup]

end Density

/-- Applying a channel to the null state and all alternatives cannot increase divergence. -/
theorem QuantumChannel.hypothesisTestingRelativeEntropy_map_le (Φ : QuantumChannel H K)
    (ρ : Density H) (ε : unitInterval) (S : Set (Density H)) :
    (Φ.map ρ).hypothesisTestingRelativeEntropy ε (Φ.map '' S) ≤
      ρ.hypothesisTestingRelativeEntropy ε S :=
  unitInterval.strictAnti_negLog.antitone (Φ.optimalTypeIIError_le_map ρ ε S)

end Qudit
