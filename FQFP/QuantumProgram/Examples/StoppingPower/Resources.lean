/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
google-deepmind/formal-quantum-computation @ a88de8ff65d78af564b2373088ca369dc95f6547
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/PosPrep80BhmtCert.lean
(TeleSpec, telePoolSpec_2 through telePoolSpec_39, hsBranchesIdx_0 through hsBranchesIdx_5,
cHsSplit_0 through cHsSplit_5).
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/PosPrep80VepCore.lean
(hsFlipsIdx_0 through hsFlipsIdx_5, scr20_128, wPmPar_128, rK_128).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.Multiplexor

/-!
# Kernel-checked native resource comparisons

All counts below inspect the real instruction blocks. The six splits occur with unary-fork
wrappers between them in the head-shell PREP: their sum is an accounting total, not a claim
that the six gates may be executed consecutively as a replacement for that preparation.
-/

@[expose] public section

namespace QuantumProgram.StoppingPower

open CliffordT

/-- Source native instruction counts, including the Clifford expansion of inverse T. -/
def originalGates : Fin 6 → ℕ := ![243, 232, 292, 448, 722, 1046]

/-- Native instruction counts after bounded CNOT cancellation. -/
def optimizedGates : Fin 6 → ℕ := ![239, 230, 272, 406, 630, 912]

/-- Source CNOT counts. -/
def originalCnots : Fin 6 → ℕ := ![127, 116, 188, 326, 600, 936]

/-- CNOT counts after optimization. -/
def optimizedCnots : Fin 6 → ℕ := ![123, 114, 168, 284, 508, 802]

/-- Exact T counts, unchanged by a pass that only deletes CNOTs. -/
def tGates : Fin 6 → ℕ := ![38, 38, 34, 40, 40, 36]

/-- Source counts are computed from the transcribed native blocks. -/
theorem original_counts (i : Fin 6) :
    resource false (fun _ => true) i = originalGates i ∧
    resource false (Instruction.isGate .cnot) i = originalCnots i ∧
    resource false (Instruction.isGate .t) i = tGates i ∧
    resource false (Instruction.isGate .toffoli) i = 0 := by
  fin_cases i <;> decide +kernel

/-- Optimized counts are checked by the kernel against the actual cancellation output. -/
theorem optimized_counts (i : Fin 6) :
    resource true (fun _ => true) i = optimizedGates i ∧
    resource true (Instruction.isGate .cnot) i = optimizedCnots i ∧
    resource true (Instruction.isGate .t) i = tGates i ∧
    resource true (Instruction.isGate .toffoli) i = 0 := by
  fin_cases i <;> decide +kernel

/-- No scan sees more than 90 native gates, regardless of the total algorithm size. -/
theorem window_bound (i : Fin 6) : ∀ b ∈ referenceBlocks i, b.length ≤ 90 := by
  fin_cases i <;> decide +kernel

/-- Each synthesis word has the required production length. -/
theorem word_lengths (i : Fin 6) : ∀ b ∈ branches i,
    b.2.backward.length = layerCount i ∧ b.2.forward.length = layerCount i := by
  fin_cases i <;> decide +kernel

/-- Source inverse counts include the literal inverse Clifford expansion. -/
def originalInverseGates : Fin 6 → ℕ := ![338, 327, 377, 548, 822, 1136]

/-- Inverse instances save the same CNOTs, without assuming forward/inverse gate lengths agree. -/
def optimizedInverseGates : Fin 6 → ℕ := ![334, 325, 357, 506, 730, 1002]

/-- Kernel-checked resources for the actual unpreparation blocks. -/
theorem inverse_counts (i : Fin 6) :
    (inverseMultiplexor i).count false (fun _ => true) = originalInverseGates i ∧
    (inverseMultiplexor i).count true (fun _ => true) = optimizedInverseGates i ∧
    (inverseMultiplexor i).count false (Instruction.isGate .cnot) = originalCnots i ∧
    (inverseMultiplexor i).count true (Instruction.isGate .cnot) = optimizedCnots i ∧
    (inverseMultiplexor i).count false (Instruction.isGate .t) = tGates i ∧
    (inverseMultiplexor i).count true (Instruction.isGate .t) = tGates i ∧
    (inverseMultiplexor i).count true (Instruction.isGate .toffoli) = 0 := by
  fin_cases i <;> decide +kernel

/-- One occurrence of each split in a forward head-shell preparation. -/
def bankCost (optimized : Bool) (select : Instruction 128 → Bool) : ℕ :=
  ∑ i : Fin 6, resource optimized select i

/-- Exact totals from the checked instances: 294 CNOTs saved and no change in T count. -/
theorem bank_comparison :
    bankCost false (fun _ => true) = 2983 ∧ bankCost true (fun _ => true) = 2689 ∧
    bankCost false (Instruction.isGate .cnot) = 2293 ∧
    bankCost true (Instruction.isGate .cnot) = 1999 ∧
    bankCost false (Instruction.isGate .t) = 226 ∧
    bankCost true (Instruction.isGate .t) = 226 := by
  simp only [bankCost, (original_counts _).1, (optimized_counts _).1,
    (original_counts _).2.1, (optimized_counts _).2.1,
    (original_counts _).2.2.1, (optimized_counts _).2.2.1]
  decide

/-- The source and optimized inverse banks have the same T cost and the same CNOT saving. -/
theorem inverse_bank_comparison :
    (∑ i : Fin 6, (inverseMultiplexor i).count false (fun _ => true)) = 3548 ∧
    (∑ i : Fin 6, (inverseMultiplexor i).count true (fun _ => true)) = 3254 ∧
    (∑ i : Fin 6, (inverseMultiplexor i).count false (Instruction.isGate .cnot)) = 2293 ∧
    (∑ i : Fin 6, (inverseMultiplexor i).count true (Instruction.isGate .cnot)) = 1999 ∧
    (∑ i : Fin 6, (inverseMultiplexor i).count true (Instruction.isGate .t)) = 226 := by
  simp only [(inverse_counts _).1, (inverse_counts _).2.1, (inverse_counts _).2.2.1,
    (inverse_counts _).2.2.2.1, (inverse_counts _).2.2.2.2.2.1]
  decide

/-- Repeated native calls retain the one-body AST, including for zero calls. -/
def repeatedMultiplexor (calls : ℕ) (i : Fin 6) : BlockCircuit 128 :=
  .repeat calls (multiplexor i)

/-- The operator of repetition is a power; the optimizer preserves that power exactly. -/
theorem repeated_correct (calls : ℕ) (i : Fin 6) :
    (repeatedMultiplexor calls i).toOperator true = denote (sourceCircuit i) ^ calls := by
  change (multiplexor i).toOperator true ^ calls = _
  rw [toOperator_source]

/-- Closed CNOT count of any number of repetitions, without generating a gate list. -/
theorem repeated_cnot_counts (calls : ℕ) (i : Fin 6) :
    (repeatedMultiplexor calls i).count false (Instruction.isGate .cnot) =
      calls * originalCnots i ∧
    (repeatedMultiplexor calls i).count true (Instruction.isGate .cnot) =
      calls * optimizedCnots i := by
  change calls * resource false _ i = _ ∧ calls * resource true _ i = _
  rw [(original_counts i).2.1, (optimized_counts i).2.1]
  exact ⟨rfl, rfl⟩

/-- There are at most 46 structure nodes, even for arbitrarily many repetitions. -/
theorem repeated_node_bound (calls : ℕ) (i : Fin 6) :
    (repeatedMultiplexor calls i).nodeCount ≤ 46 := by
  change 1 + (multiplexor i).nodeCount ≤ 46
  fin_cases i <;> decide +kernel

end QuantumProgram.StoppingPower
