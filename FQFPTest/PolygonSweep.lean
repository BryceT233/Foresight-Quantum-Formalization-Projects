/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.PolygonSweep

/-!
# Regression checks for finite polygon sweeps

The zero cutoff emits only the residual stage. A single generator emits one gate.
The order-two word is checked in a potentially noncommutative operator algebra.
-/

open QuantumProgram TrotterError

example (δ : ℝ) :
    (sweepCircuit 1 δ 0).expand (fun g => [g]) = [(0, 1)] := by
  change [(0, sweepTail δ 0)] = _
  rw [sweepTail_zero]

example : polygonVertices 2 = [1, 2, 3] := by decide

example : polygonVertices 3 = [1, 2, 3, 4, 5] := by decide

example (δ ρ : ℝ) :
    exponentialCount (polygonCircuit 1 2 δ ρ) =
      2 * (polygonCutoff 2 δ ρ 1 + 1) + polygonCutoff 2 δ ρ 2 + 1 := by
  rw [exponentialCount_polygonCircuit, polygonStageCount_eq (by decide : 0 < 2),
    show Finset.Ico 1 2 = {1} by decide]
  simp

example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] {m : ℕ}
    (K : Fin m → A) (hK : ∀ i, star (K i) = -K i) (δ ρ : ℝ) :
    let Q (j : ℕ) := finiteSweep K hK (polygonStep 2 δ j) (polygonCutoff 2 δ ρ j)
    (polygonCircuit m 2 δ ρ).denote (exponentialGate K hK) = Q 1 * (Q 2)⁻¹ * Q 3 := by
  rw [denote_polygonCircuit, show polygonVertices 2 = [1, 2, 3] by decide]
  simp [mul_assoc]
