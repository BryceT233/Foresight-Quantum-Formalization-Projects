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
QuantumComputationDiscoveries/Algorithms/StoppingPower/Solution/ZeroAncUspGates.lean
(cnotIf, cnotList, syllB0, syllB1, cMuxLayer, cMuxWord).
QuantumComputation/Circuits/Gates.lean (inverse primitive emission).
Upstream files have no Authors line.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.StoppingPower.Data
public import FQFP.QuantumProgram.Circuit.Compilation.CliffordT

/-!
# Native head-shell multiplexors from the live StoppingPower endpoint

`referenceBlocks` transcribes `cTeleMux`, using the actual six production tables and physical
128-wire layout. Each optimization window contains at most two successive mux layers.
Only these bounded native lists are scanned; the enclosing sequence and arbitrary repetitions
are interpreted structurally. `optimized_correct` proves exact operator equality on ALL
128-qubit states, not just classical or one-hot inputs. Thus the upstream clean-workspace and
amplitude specifications are preserved whenever they hold for the reference circuit.

This module does not claim to port the full Hamiltonian simulation correctness theorem.
The inverse emission uses the upstream alphabet: T inverse is T; S; Z, costing one T.
-/

@[expose] public section

namespace QuantumProgram.StoppingPower

open CliffordT Qudit

/-- Ordered CNOT operands. -/
def pairWires {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Match the upstream safe wrapper: coinciding operands produce no gate. -/
def cnotIf {n : ℕ} (c t : Fin n) : List (Instruction n) :=
  if h : c = t then [] else [⟨.cnot, pairWires c t h⟩]

/-- XOR all listed controls into a target, in source order. -/
def cnotList {n : ℕ} (cs : List (Fin n)) (t : Fin n) : List (Instruction n) :=
  cs.flatMap (fun c => cnotIf c t)

/-- Inverse primitive emission in the upstream Clifford+T alphabet. -/
def inverseGate {n : ℕ} (g : Instruction n) : List (Instruction n) :=
  match g with
  | ⟨.t, r⟩ => [⟨.t, r⟩, ⟨.s, r⟩, ⟨.z, r⟩]
  | ⟨.s, r⟩ => [⟨.s, r⟩, ⟨.z, r⟩]
  | g => [g]

/-- Every emitted inverse is an exact left inverse of its native instruction. -/
theorem inverseGate_mul {n : ℕ} (g : Instruction n) :
    denote (inverseGate g) * g.program.toOperator = 1 := by
  obtain ⟨g, r⟩ := g
  cases g
  all_goals simp only [inverseGate, denote_cons, denote_nil, one_mul]
  case x =>
    exact map_mul_eq_one (StraightLine.singleSiteLift (fun _ => Qubit) r)
      Qubit.pauliX_mul_self
  case y =>
    exact map_mul_eq_one (StraightLine.singleSiteLift (fun _ => Qubit) r)
      Qubit.pauliY_mul_self
  case z =>
    exact map_mul_eq_one (StraightLine.singleSiteLift (fun _ => Qubit) r)
      Qubit.pauliZ_mul_self
  case h =>
    exact map_mul_eq_one (StraightLine.singleSiteLift (fun _ => Qubit) r)
      Qubit.H_mul_self
  case s =>
    change (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.pauliZ *
      (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.S *
      (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.S = 1
    rw [mul_assoc, ← map_mul, Qubit.S_mul_self, ← map_mul, Qubit.pauliZ_mul_self, map_one]
  case t =>
    change (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.pauliZ *
      (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.S *
      (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.T *
      (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.T = 1
    simp only [← map_mul]
    rw [mul_assoc _ Qubit.T Qubit.T, Qubit.T_mul_self, mul_assoc, Qubit.S_mul_self,
      Qubit.pauliZ_mul_self, map_one]
  case cnot => exact cnot_mul_self r
  case swap => exact swap_mul_self r
  case toffoli => exact toffoli_mul_self r

/-- Inverse execution reverses the instruction order before inverting each primitive. -/
def inverseBlock {n : ℕ} (gs : List (Instruction n)) : List (Instruction n) :=
  gs.reverse.flatMap inverseGate

/-- A production mux layer: compute parity, conjugate T, erase parity, H, final XOR. -/
def muxLayer {n : ℕ} (us : List (Fin n × Fin 4)) (parity target : Fin n) :
    List (Instruction n) :=
  let low := (us.filter (fun p => p.2.val % 2 == 1)).map Prod.fst
  let high := (us.filter (fun p => p.2.val == 1 || p.2.val == 2)).map Prod.fst
  cnotList low parity ++ cnotIf parity target ++ [.onWire .t target] ++
    cnotIf parity target ++ cnotList low parity ++ [.onWire .h target] ++ cnotList high target

/-- Source recursion of `cMuxWord`, retaining the layers before flattening. -/
def wordLayers {n : ℕ} : ℕ → List (Fin n × List (Fin 4)) → Fin n → Fin n →
    List (List (Instruction n))
  | 0, _, _, _ => []
  | k + 1, br, parity, target =>
      muxLayer (br.map (fun p => (p.1, p.2.headD 0))) parity target ::
        wordLayers k (br.map (fun p => (p.1, p.2.tail))) parity target

/-- Pair adjacent blocks; an odd final block is retained. -/
def pairBlocks {α : Type*} : List (List α) → List (List α)
  | a :: b :: rest => (a ++ b) :: pairBlocks rest
  | bs => bs

/-- Pairing blocks changes no instruction or execution order. -/
theorem flatten_pairBlocks {α : Type*} : ∀ bs : List (List α),
    (pairBlocks bs).flatten = bs.flatten
  | [] | [_] => rfl
  | a :: b :: rest => by simp only [pairBlocks, List.flatten_cons, flatten_pairBlocks,
      List.append_assoc]

/-- Pair successive source layers to bound each cancellation scan. -/
def wordBlocks {n : ℕ} (layers : ℕ) (br : List (Fin n × List (Fin 4)))
    (parity target : Fin n) : List (List (Instruction n)) :=
  pairBlocks (wordLayers layers br parity target)

/-- Inverting a concatenation reverses its two components. -/
theorem inverseBlock_append {n : ℕ} (a b : List (Instruction n)) :
    inverseBlock (a ++ b) = inverseBlock b ++ inverseBlock a := by
  simp only [inverseBlock, List.reverse_append, List.flatMap_append]

/-- Source inverse emission cancels the original operator, with no phase ambiguity. -/
theorem inverseBlock_mul {n : ℕ} (gs : List (Instruction n)) :
    denote (inverseBlock gs) * denote gs = 1 := by
  induction gs with
  | nil => simp [inverseBlock, denote_nil]
  | cons g gs ih =>
      have hinv : inverseBlock (g :: gs) = inverseBlock gs ++ inverseGate g := by
        simp only [inverseBlock, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hinv, denote_append, denote_cons,
        mul_assoc, ← mul_assoc (denote (inverseBlock gs)), ih, one_mul, inverseGate_mul]

/-- The native inverse is the adjoint, not merely a classical inverse on basis labels. -/
theorem denote_inverseBlock {n : ℕ} (gs : List (Instruction n)) :
    denote (inverseBlock gs) = (denote gs).adjoint := by
  have hu : denote gs * (denote gs).adjoint = 1 := by
    have h := congrArg (endAlgEquiv (qubitMemory n))
      (Unitary.mul_star_self_of_mem (program gs).denoteEnd_mem_unitary)
    simpa only [UnitaryProgram.toOperator, map_mul, endAlgEquiv_star, map_one] using h
  calc
    denote (inverseBlock gs) = denote (inverseBlock gs) *
        (denote gs * (denote gs).adjoint) := by rw [hu, mul_one]
    _ = (denote gs).adjoint := by rw [← mul_assoc, inverseBlock_mul, one_mul]

/-- Blockwise inversion is the source native inverse, without flattening the program. -/
theorem flatten_inverseBlocks {n : ℕ} (bs : List (List (Instruction n))) :
    (bs.reverse.map inverseBlock).flatten = inverseBlock bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        inverseBlock_append, ih]

/-- The physical control bank used by the upstream 128-wire PREP. -/
def controlWire (i : Fin 20) : Fin 128 := ⟨86 + i.val, by lia⟩

/-- Physical target of each head-shell split, reversing the six-bit register order. -/
def targetWire (i : Fin 6) : Fin 128 := ⟨69 + (5 - i.val), by lia⟩

/-- Production branches on their physical wires. -/
def branches (i : Fin 6) : List (Fin 128 × RotationSpec) :=
  (branchTable i).map fun p => (controlWire p.1, rotationTable p.2)

/-- Source-ordered, bounded native blocks of one real `cTeleMux` instance. -/
def referenceBlocks (i : Fin 6) : List (List (Instruction 128)) :=
  let br := branches i
  let target := targetWire i
  let back := wordBlocks (layerCount i) (br.map (fun p => (p.1, p.2.backward))) 106 target
  let fwd := wordBlocks (layerCount i) (br.map (fun p => (p.1, p.2.forward))) 106 target
  let selected := fun f : RotationSpec → Bool => (br.filter (fun p => f p.2)).map Prod.fst
  back.reverse.map inverseBlock ++
    [cnotList (selected RotationSpec.middleX) target ++ [.onWire .h target] ++
      cnotList (selected RotationSpec.middleZ) target ++ [.onWire .h target]] ++
    fwd ++ [cnotList (selected RotationSpec.finalX) target ++
      cnotList ((flipTable i).map controlWire) target]

/-- Literal native translation of `cTeleMux`, used only as a semantic reference. -/
def sourceCircuit (i : Fin 6) : List (Instruction 128) :=
  let br := branches i
  let target := targetWire i
  let back := (wordLayers (layerCount i) (br.map (fun p => (p.1, p.2.backward)))
    106 target).flatten
  let fwd := (wordLayers (layerCount i) (br.map (fun p => (p.1, p.2.forward)))
    106 target).flatten
  let selected := fun f : RotationSpec → Bool => (br.filter (fun p => f p.2)).map Prod.fst
  inverseBlock back ++ cnotList (selected RotationSpec.middleX) target ++
    [.onWire .h target] ++ cnotList (selected RotationSpec.middleZ) target ++
    [.onWire .h target] ++ fwd ++ cnotList (selected RotationSpec.finalX) target ++
    cnotList ((flipTable i).map controlWire) target

/-- The bounded windows contain exactly the source program's native instructions. -/
theorem referenceBlocks_flatten (i : Fin 6) :
    (referenceBlocks i).flatten = sourceCircuit i := by
  simp only [referenceBlocks, sourceCircuit, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, flatten_inverseBlocks, wordBlocks,
    flatten_pairBlocks, List.append_assoc]

/-- A real head-shell split, retaining native block boundaries. -/
def multiplexor (i : Fin 6) : BlockCircuit 128 := .ofBlocks (referenceBlocks i)

/-- The source inverse used by the unpreparation, retaining the same bounded windows. -/
def inverseMultiplexor (i : Fin 6) : BlockCircuit 128 :=
  .ofBlocks ((referenceBlocks i).reverse.map inverseBlock)

/-- Native emission of the unoptimized plan is exactly the transcribed source program. -/
theorem emit_reference (i : Fin 6) : (multiplexor i).emit false = sourceCircuit i := by
  rw [multiplexor, BlockCircuit.emit_ofBlocks]
  change ((referenceBlocks i).map id).flatten = sourceCircuit i
  rw [List.map_id, referenceBlocks_flatten]

/-- Unpreparation emits the exact native inverse of the source transcription. -/
theorem emit_inverse_reference (i : Fin 6) :
    (inverseMultiplexor i).emit false = inverseBlock (sourceCircuit i) := by
  rw [inverseMultiplexor, BlockCircuit.emit_ofBlocks]
  change (((referenceBlocks i).reverse.map inverseBlock).map id).flatten = _
  rw [List.map_id, flatten_inverseBlocks, referenceBlocks_flatten]

/-- Exact operator correspondence to the literal source transcription. -/
theorem toOperator_source (i : Fin 6) :
    (multiplexor i).toOperator true = denote (sourceCircuit i) := by
  rw [BlockCircuit.toOperator_optimized, ← BlockCircuit.denote_emit, emit_reference]

/-- Optimized unpreparation is the exact adjoint of the source preparation. -/
theorem toOperator_inverse_source (i : Fin 6) :
    (inverseMultiplexor i).toOperator true = (denote (sourceCircuit i)).adjoint := by
  rw [BlockCircuit.toOperator_optimized, ← BlockCircuit.denote_emit,
    emit_inverse_reference, denote_inverseBlock]

/-- Exact replacement on the entire memory, including entanglement and global phase. -/
theorem optimized_correct (i : Fin 6) :
    (multiplexor i).toOperator true = (multiplexor i).toOperator false :=
  (multiplexor i).toOperator_optimized

/-- The replacement introduces zero additional operator-norm error. -/
theorem optimization_error (i : Fin 6) :
    ‖(multiplexor i).toOperator true - (multiplexor i).toOperator false‖ = 0 := by
  rw [optimized_correct, sub_self, norm_zero]

/-- Every existing subspace error bound transfers with precisely the same epsilon. -/
theorem approximation_iff (i : Fin 6) (U P : Qudit.Operator (qubitMemory 128)) (ε : ℝ) :
    ‖((multiplexor i).toOperator true - U) * P‖ ≤ ε ↔
      ‖((multiplexor i).toOperator false - U) * P‖ ≤ ε := by
  rw [optimized_correct]

/-- All compiled classical-quantum terminal outputs are preserved. -/
theorem compiled_correct (i : Fin 6) :
    (Circuit.compile (.ofList ((multiplexor i).emit true))).outputKernel =
      (Circuit.compile (.ofList ((multiplexor i).emit false))).outputKernel :=
  (multiplexor i).outputKernel_emit

/-- Place an optimized split inside arbitrary native prefixes, suffixes and larger registers. -/
theorem embedded_correct {n : ℕ} (i : Fin 6) (r : Fin 128 ↪ Fin n)
    (pre post : List (Instruction n)) :
    denote (pre ++ ((multiplexor i).emit true).map (Instruction.reindex r) ++ post) =
      denote (pre ++ ((multiplexor i).emit false).map (Instruction.reindex r) ++ post) :=
  denote_replace_reindex r
    (((multiplexor i).denote_emit true).trans
      ((optimized_correct i).trans ((multiplexor i).denote_emit false).symm)) pre post

/-- Per-instance native count; passing `fun _ => true` counts all instructions. -/
def resource (optimized : Bool) (select : Instruction 128 → Bool) (i : Fin 6) : ℕ :=
  (multiplexor i).count optimized select

end QuantumProgram.StoppingPower
