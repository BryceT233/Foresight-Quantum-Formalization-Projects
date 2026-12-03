/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.BracketBound

/-!
# Physical commutator rows of the sweep correction

A stage label retains its clock direction and its physical generator, including the
half weight at the outside of a Strang step. The clock correction can be evaluated
as a finite sum of entire functions times physical commutators.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP ClockBracketTerm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- A signed, weighted physical stage of a prescribed Strang step. -/
abbrev SweepStage (H : List A) := {p // p ∈ strangClockStages (-1) H}

/-- Scalar differential expressions and physical words of the order-`n` sweep correction. -/
def sweepCorrectionRows (H : List A) (n : ℕ) : List (ClockBracketTerm (SweepStage H)) :=
  logRows (fun p ↦ p.val.1) (strangClockStages (-1) H).attach n

/-- Entire-function identity between the actual logarithm correction and its physical rows. -/
theorem sum_sweepCorrectionRows (H : List A) (n : ℕ) (hn : 1 < n) :
    ((sweepCorrectionRows H n).map (eval fun p ↦ p.val.2)).sum = sweepCorrection H n := by
  rw [sweepCorrectionRows, sum_eval_logRows _ _ _ _ hn, sweepCorrection, strangClockCorrection,
    strangClockFields]
  have hs := strangClockStages_map (sweepPotentialMap (A := A)) (-1) H
  change strangClockStages (-1) (H.map sweepClockPotential) = _ at hs
  rw [hs, List.map_map]
  congr 2
  exact List.attach_map_val (l := strangClockStages (-1) H)
    (f := fun p ↦ clockField (clockDerivative A) p.1 (sweepClockPotential p.2))

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- The sum of the suprema for fixed physical degree has a common integrable envelope.
The exponential base depends only on the number of clock stages. -/
theorem sum_diskNorm_sweepCorrectionRows_le (H : List A) (n d : ℕ) (hn : 0 < n) (s : ℝ) :
    (((sweepCorrectionRows H n).filter (fun p ↦ p.word.length = d)).map (diskNorm · s)).sum ≤
      ((2 ^ max 1 (2 * H.length - 1) * 4 : ℝ) * (8 * Real.exp 1) * Real.exp 1) ^ n *
        (n - d).factorial * sweepWeight s := by
  have hb (p : SweepStage H) : |p.val.1| ≤ 1 := by
    simpa using (abs_speed_strangClockStages (-1) H p.property).le
  simpa [sweepCorrectionRows, length_strangClockStages] using
    sum_diskNorm_logRows_le _ hb (strangClockStages (-1) H).attach n d hn s

end TrotterError
