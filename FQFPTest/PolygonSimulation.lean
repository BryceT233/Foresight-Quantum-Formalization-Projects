/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.PolygonSimulation

/-!
# Acceptance checks for time subdivision

A short evolution needs one full block. An integral number of saturated intervals
recovers the four-thirds exponent exactly. The program checks use unscaled qudit terms.
-/

open QuantumProgram TrotterError NormedSpace

example {s : ℝ} {q : ℕ} (hq : 2 ≤ q) (hs : 0 < s) (hshort : s ≤ (q : ℝ) ^ (2 / 3 : ℝ)) :
    polygonIntervals s q = 1 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  apply le_antisymm _ (polygonIntervals_spec hs hq).1
  apply Nat.ceil_le.mpr
  simpa using (div_le_one (by positivity)).mpr hshort

example (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    let s := (n : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ)
    polygonIntervals s q = n ∧
      (polygonIntervals s q : ℝ) * (q : ℝ) ^ 2 = s * (q : ℝ) ^ (4 / 3 : ℝ) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (by lia)
  have hc : polygonIntervals ((n : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ)) q = n := by
    simp [polygonIntervals, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hq' _).ne']
  refine ⟨hc, ?_⟩
  rw [hc, mul_assoc, ← Real.rpow_add hq']
  norm_num

variable {S : Qudit} {m : ℕ} (h : Fin m → selfAdjoint (Qudit.Operator S))

example (hcomm : ∀ i j, Commute (h i).val (h j).val) (t ε : ℝ) :
    (polygonSimulationProgram h t ε).toOperator =
        exp (((-Complex.I) * (t : ℂ)) • ∑ i, (h i).val) ∧
      exponentialCount (polygonSimulationCircuit (fun i ↦ (h i).val) t ε) = m := by
  rw [toOperator_polygonSimulationProgram, ← hamiltonianEvolution_eq]
  exact polygonSimulationCircuit_exact_of_commuting _ (fun i ↦ (h i).prop.star_eq)
    ((pairCommutatorNormSum_eq_zero_iff _).mpr hcomm) t ε

example (ha : 0 < pairCommutatorNormSum (fun i ↦ (h i).val)) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) :
    let H := fun i ↦ (h i).val
    let L := max 2 (Real.log (pairCommutatorNormSum H * t / (generatorNormSum H * ε)))
    ‖(polygonSimulationProgram h t ε).toOperator - exp (((-Complex.I) * (t : ℂ)) • ∑ i, H i)‖ ≤ ε ∧
      (((polygonSimulationCircuit H t ε).expand fun g ↦ [g]).length : ℝ) ≤
        polygonTimeCostConstant m *
          ((t * generatorNormSum H * L ^ (4 / 3 : ℝ) + L ^ 2) * Real.log L ^ 2) := by
  dsimp only
  rw [toOperator_polygonSimulationProgram, ← hamiltonianEvolution_eq,
    length_expand_exponentialGates]
  exact polygonSimulationCircuit_error_cost _ (fun i ↦ (h i).prop.star_eq) ha ht hε

#print axioms polygonIntervals_mul_sq_le
#print axioms polygonSimulationCircuit_exact_of_commuting
#print axioms polygonSimulationCircuit_error_cost
#print axioms toOperator_polygonSimulationProgram
