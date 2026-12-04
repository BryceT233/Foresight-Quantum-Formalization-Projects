/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.PhaseEstimation.Estimator

/-!
# Regression tests for finite-error phase estimation
-/

open QuantumProgram.PhaseEstimation

noncomputable section

-- The two endpoint energies give identical output probabilities on the register.
example (m : ℕ) (y : ℤ) : readout (2 ^ m) 1 y = readout (2 ^ m) 0 y := by
  unfold readout
  rw [← kernel_sub_int (2 ^ m) (1 - y / (2 ^ m : ℕ)) 1]
  push_cast
  ring_nf

-- A dyadic eigenphase is read exactly, including by the feedback implementation.
example : feedback 3 (3 / 8) 3 = 1 := by
  rw [feedback_eq_readout 3 _ (by decide : 3 < 2 ^ 3)]
  norm_num [readout, kernel_zero]

-- Off-grid phases also satisfy the two-sided tail bound at a computable sufficient depth.
private lemma six_bits : confidenceBits (1 / 16) (1 / 4) = 6 := by
  norm_num [confidenceBits, bitsForSize, tailBins]
  decide

example : failure 64 (7 / 30) (1 / 16) ≤ 1 / 4 := by
  have h := failure_confidenceBits_le (δ := 1 / 16) (p := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (7 / 30)
  rw [six_bits] at h
  exact h

-- Two stages divide the simulation budget in the ratio 1:2.
example (E : ℝ) : allocation 2 E 0 = E / 3 ∧ allocation 2 E 1 = 2 * E / 3 := by
  constructor <;> norm_num [allocation, tolerance, weight, weightSum_eq] <;> ring

-- A guarded phase near the upper edge still decodes with an ordinary energy error bound.
example : |energy 3 (7 / 8) - energy 3 (6 / 7)| ≤ 2 * 3 * (1 / 20) :=
  energy_error_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨0, by norm_num⟩

#print axioms QuantumProgram.PhaseEstimation.inverseCircuit_amplitude
#print axioms QuantumProgram.PhaseEstimation.feedback_eq_readout
#print axioms QuantumProgram.PhaseEstimation.estimate_energy_success
#print axioms QuantumProgram.PhaseEstimation.confidence_rotations_le
