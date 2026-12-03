/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.IsingChain.StrangExamples
import FQFP.QuantumProgram.Circuit.StraightLine.Fusion

/-!
# Structural repetition regressions

Noncommutative traces check execution order. Large resource queries reduce the actual
definitions, without rewriting by closed-form count theorems or emitting native lists.
The Ising cases cover empty repetition, endpoint layers, and a chain with no edges.
The compiled straight-line cases cover long lists and the order of skipped gates.
-/

open QuantumProgram QuantumProgram.IsingChain

private def traceCircuit : StructuredCircuit Nat :=
  (StructuredCircuit.gate 1).seq (.repeat 2 ((.gate 2 : StructuredCircuit Nat).seq (.gate 3)))

example : traceCircuit.expand (fun g => [g]) = [1, 2, 3, 2, 3] := rfl

example : traceCircuit.denote (M := Function.End ℕ) (fun g x => 10 * x + g) 0 =
    12323 := rfl

#guard StraightLine.weightedCost (fun n => n + 4) (List.replicate 2000000 3) == 14000000

#guard
  let skipped := 1 :: List.replicate 2000000 2
  let rule (g : Nat) := if g == 9 then some [3, 4] else none
  let skip (g : Nat) := g != 0 && g != 9
  StraightLine.fuseFirst? rule skip (skipped ++ [9, 7, 9]) == some (skipped ++ [3, 4, 7, 9]) &&
    (StraightLine.fuseFirst? rule skip (skipped ++ [0, 9])).isNone

example : (StructuredCircuit.repeat 1000000000
    (.repeat 1000000000 (.gate ()))).weightedCost (fun _ => (1 : ℕ)) =
      1000000000000000000 := rfl

example (L : Layer) (t : ℝ) :
    (strangPlan L t 0).nodeCount = 1 ∧
      (strangPlan L t 0).gateCount 999 = 0 := ⟨rfl, rfl⟩

example (t : ℝ) :
    (strangPlan .field t 1).cnotCount 1 = 2 ∧
      (strangPlan .field t 1).rotationCount 1 = 5 ∧
      (strangPlan .interaction t 1).cnotCount 1 = 4 ∧
      (strangPlan .interaction t 1).rotationCount 1 = 4 := ⟨rfl, rfl, rfl, rfl⟩

example (t : ℝ) :
    (strangPlan .field t 1000000000).nodeCount = 10 ∧
      (strangPlan .field t 1000000000).cnotCount 999 = 1998000000000 ∧
      (strangPlan .field t 1000000000).rotationCount 999 = 1999000001000 ∧
      (strangPlan .field t 1000000000).gateCount 999 = 3997000001000 := by
  simp only [strangPlan, StructuredCircuit.nodeCount, LayerCircuit.cnotCount,
    LayerCircuit.rotationCount, LayerCircuit.gateCount, StructuredCircuit.weightedCost,
    Layer.cnotCount, Layer.rotationCount, Layer.gateCount, Layer.other, smul_eq_mul]
  norm_num

example (t : ℝ) :
    (strangPlan .interaction t 1000000000).cnotCount 999 = 1998000001998 ∧
      (strangPlan .interaction t 1000000000).rotationCount 999 = 1999000000999 ∧
      (strangPlan .interaction t 1000000000).gateCount 999 = 3997000002997 := by
  simp only [strangPlan, LayerCircuit.cnotCount, LayerCircuit.rotationCount,
    LayerCircuit.gateCount, StructuredCircuit.weightedCost, Layer.cnotCount, Layer.rotationCount,
    Layer.gateCount, Layer.other, smul_eq_mul]
  norm_num

example (t : ℝ) :
    (strangPlan .field t 1000000000).cnotCount 0 = 0 ∧
      (strangPlan .field t 1000000000).rotationCount 0 = 1000000001 ∧
      (strangPlan .interaction t 1000000000).rotationCount 0 = 1000000000 := by
  simp only [strangPlan, LayerCircuit.cnotCount, LayerCircuit.rotationCount,
    StructuredCircuit.weightedCost, Layer.cnotCount, Layer.rotationCount, Layer.other, smul_eq_mul]
  norm_num

example : (selectedPlan ![1, 1] ![1] 1 (1 / 100)).cnotCount 1 = 24 := by
  rw [selectedPlan, cnotCounts_coupling_unit.2.2.2, strangCandidatePlan,
    stepCounts_coupling_unit.2.1]
  rfl

example : (selectedPlan ![1, 1] ![8] 1 (1 / 100)).cnotCount 1 = 116 := by
  rw [selectedPlan, cnotCounts_coupling_eight.2.2.2, strangCandidatePlan,
    stepCounts_coupling_eight.2.2]
  rfl

example (h : Fin 1 → ℝ) (J : Fin 0 → ℝ) (t ε : ℝ) :
    selectedLayer h J t ε = .field := by
  simp only [selectedLayer, selectedPlanLayerBy, minOn_eq_ite, strangCandidatePlan,
    cnotCount_strangPlan _ _ _ (strangSteps_pos ..), Nat.mul_zero, Nat.zero_mul, le_refl, ite_true]
