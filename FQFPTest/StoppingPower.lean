/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Examples.StoppingPower.StreamSchedule
import FQFP.QuantumProgram.Examples.StoppingPower.InPlaceAdder

/-!
# StoppingPower regressions

Shared targets must permit cancellation, but reversed control/target directions must block it.
The production regression retains a billion calls structurally and uses proved leaf costs.
-/

open QuantumProgram QuantumProgram.CliffordT QuantumProgram.StoppingPower

private def cx (c t : Fin 3) (h : c ≠ t) : Instruction 3 := ⟨.cnot, pairWires c t h⟩

example : cancelCnots [cx 0 2 (by decide), cx 1 2 (by decide), cx 0 2 (by decide)] =
    [cx 1 2 (by decide)] := by decide

example : cancelCnots [cx 0 1 (by decide), cx 1 0 (by decide), cx 0 1 (by decide)] =
    [cx 0 1 (by decide), cx 1 0 (by decide), cx 0 1 (by decide)] := by decide

example : pairBlocks ([[1], [2], [3]] : List (List ℕ)) = [[1, 2], [3]] := rfl

example : (repeatedMultiplexor 0 5).count true (Instruction.isGate .cnot) = 0 := rfl

example : (repeatedMultiplexor 1000000000 5).count true (Instruction.isGate .cnot) =
    802000000000 := by
  have h : (1000000000 : ℕ) * optimizedCnots 5 = 802000000000 := by
    norm_num [optimizedCnots]
  exact (repeated_cnot_counts 1000000000 5).2.trans h

example : (repeatedMultiplexor 1000000000 5).nodeCount ≤ 46 :=
  repeated_node_bound _ _

-- Exported correctness proofs must use only Lean's standard foundational axioms.
#print axioms optimized_correct
#print axioms toOperator_source
#print axioms denote_inverseBlock
#print axioms compiled_correct
#print axioms optimized_counts
#print axioms endpoint_projected_saving

-- These are call-schedule and source-budget tests, not native-backend equivalence tests.
open StreamSchedule

-- The backend can distinguish tiers on dirty inputs and still implement a repeatable schedule.
private def axisStep (c : Call) : Function.End ℕ := fun x =>
  if c.inverse then
    if x = c.axis.val + 1 then c.axis.val else c.variant.work
  else if x = c.axis.val then x + 1 else c.variant.work

example : axisStep ⟨0, false, .work128⟩ 10 ≠ axisStep ⟨0, false, .work164⟩ 10 := by decide

example (left right : Fin 3 → Variant) (n : ℕ) :
    AgreesOn ((StructuredCircuit.repeat n (schedule left .skip)).denote axisStep)
      ((StructuredCircuit.repeat n (schedule right .skip)).denote axisStep) {0} {0} := by
  apply denote_repeat_eq
  apply denote_schedule_eq axisStep left right .skip (fun i => {i.val})
  · intro a
    constructor <;> rintro x (rfl : x = a.val) <;> simp [axisStep]
  · intro a
    constructor <;> rintro x (rfl : x = a.val + 1) <;> simp [axisStep]
  · exact Set.mapsTo_id _

example : choose 127 = none ∧ choose 128 = some .work128 ∧
    choose 145 = some .work128 ∧ choose 146 = some .work146 ∧
    choose 163 = some .work146 ∧ choose 164 = some .work164 := by decide

example : selected 136 (by decide) = reference := by
  funext a
  fin_cases a <;> decide

example : (StructuredCircuit.repeat 1000000000
    (schedule (selected 149 (by decide)) .skip)).nodeCount = 14 := rfl

example : (StructuredCircuit.repeat 1000000000
    (schedule (selected 149 (by decide)) .skip)).weightedCost
      (fun c => c.variant.tBound) = 31240000000000 := by decide

#print axioms SelectAudit.stageA_largest
#print axioms selected_feasible
#print axioms choose_optimal
#print axioms endpoint_comparison
#print axioms projected_bound_saving

-- Native temporary AND: exact phase, branch correction and clean-target recovery.
example : TemporaryAnd.compute.count .t + TemporaryAnd.uncompute.count .t = 4 := by decide

example : TemporaryAnd.uncompute.count .cnot = 1 := by decide

example (B : Assertion (ℤ × ℕ) (qubitMemory 3)) (σ : ℤ) (cost : ℕ) :
    wp (TemporaryAnd.compute.compileWithGateCount .t) B (σ, cost) =
      wp TemporaryAnd.compute.compile (fun τ => B (τ, cost + 4)) σ := by
  have h := DynamicCircuit.wp_compileWithCost_ofList
    (D := fun _ : Fin 3 => Qudit.Qubit) (operands := @Instruction.operands 3)
    (Measurement := @Readout 3) (fun g => g.gate.program) (fun _ label => label.interpret)
    (fun g => if g.isGate .t then 1 else 0) (fun _ _ => 0) TemporaryAnd.computeGates B σ cost
  exact h

example (B : Assertion ℤ (qubitMemory 3)) :
    wp (TemporaryAnd.uncompute.compileWithGateCount .cnot) (B ∘ Prod.fst) =
      wp TemporaryAnd.uncompute.compile B ∘ Prod.fst :=
  DynamicCircuit.wp_compileWithAccounting _ _ _ _ B

#print axioms TemporaryAnd.compute_cleanState
#print axioms TemporaryAnd.compute_outer
#print axioms TemporaryAnd.readout_branch
#print axioms TemporaryAnd.wp_uncompute
#print axioms TemporaryAnd.uncompute_branch
#print axioms TemporaryAnd.uncompute_encodedState
#print axioms TemporaryAnd.compute_uncompute_outer
#print axioms TemporaryAnd.compute_with_spectator
#print axioms TemporaryAnd.uncompute_with_spectator

-- One-clean-carry full adder: carry recovery and compiler branches, not a whole CSA tree.
example : InPlaceAdder.compute.count .t + InPlaceAdder.uncompute.count .t = 4 := by decide

example : InPlaceAdder.sumBit 1 1 1 = 1 ∧ InPlaceAdder.carryBit 1 1 1 = 1 ∧
    InPlaceAdder.sumBit 0 1 0 = 1 ∧ InPlaceAdder.carryBit 0 1 0 = 0 := by decide

#print axioms cnot_basis
#print axioms orderedLift_tail
#print axioms Readout.branch_measure
#print axioms InPlaceAdder.sum_add_twice_carry
#print axioms InPlaceAdder.compute_cleanState
#print axioms InPlaceAdder.uncompute_encodedState
#print axioms InPlaceAdder.uncompute_outer
#print axioms InPlaceAdder.compute_uncompute_outer
#print axioms InPlaceAdder.uncompute_branch
#print axioms InPlaceAdder.wp_uncompute
#print axioms InPlaceAdder.compute_with_spectator
#print axioms InPlaceAdder.uncompute_with_spectator
