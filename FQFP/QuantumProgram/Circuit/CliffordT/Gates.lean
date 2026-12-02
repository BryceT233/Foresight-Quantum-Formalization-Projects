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
google-deepmind/formal-quantum-computation @ 489edc7039aa4cdded53724b39ea90e33d2c88b4
QuantumComputation/Circuits/Gates.lean (gate vocabulary and control/target order)
QuantumComputation/Circuits/Basic.lean (a primitive on an ordered register)
QuantumComputation/Circuits/DynamicCircuit.lean (one-wire readout and classical control)
QuantumComputation/Circuits/ResourceCounting.lean (worst-branch primitive counts)
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Circuit.Unitary
public import FQFP.QuantumProgram.Register.Permutation
public import FQFP.QuantumProgram.Register.TensorPower
public import FQFP.CQM.Qudit.State.Pure.Qubit

/-!
# Clifford+T gates on ordered wires

Primitive gate syntax and its unitary action on the local tensor memory.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.CliffordT

/-- Named primitives with their arities. Control wires precede targets. -/
inductive Gate : ℕ → Type where
  | x : Gate 1
  | y : Gate 1
  | z : Gate 1
  | h : Gate 1
  | s : Gate 1
  | t : Gate 1
  | cnot : Gate 2
  | swap : Gate 2
  | toffoli : Gate 3
  deriving DecidableEq

/-- The name and ordered, pairwise distinct operands of a primitive. -/
structure Instruction (n : ℕ) where
  /-- Number of local wires. -/
  {arity : ℕ}
  /-- Named primitive to apply. -/
  gate : Gate arity
  /-- Local wires in operand order. -/
  wires : Fin arity ↪ Fin n
  deriving DecidableEq

/-- Operand descriptor consumed by the FQFP compiler and support query. -/
def Instruction.operands {n : ℕ} (g : Instruction n) : (k : ℕ) × (Fin k ↪ Fin n) :=
  ⟨g.arity, g.wires⟩

/-- FQFP interpretations of the native instructions on their local tensor memories. -/
noncomputable def Gate.program {k : ℕ} : Gate k → UnitaryProgram (qubitMemory k)
  | .x => .gate (.left .whole) Qubit.pauliX
  | .y => .gate (.left .whole) Qubit.pauliY
  | .z => .gate (.left .whole) Qubit.pauliZ
  | .h => .gate (.left .whole) Qubit.H
  | .s => .gate (.left .whole) Qubit.S
  | .t => .gate (.left .whole) Qubit.T
  | .cnot => .liftGateHom (S := Qubit ⊗ Qubit) (tensorPowerMemoryEquiv Qubit 1).toStarAlgHom
      Qubit.CNOT
  | .swap => .permuteSites (ZBasis 2) (Equiv.swap 0 1)
  | .toffoli => .liftGateHom (S := Qubit ⊗ (Qubit ⊗ Qubit))
      (tensorPowerMemoryEquiv Qubit 2).toStarAlgHom (Qubit.controlled Qubit.CNOT)

/-- Match a gate name independently of its placement. -/
def Instruction.isGate {n k : ℕ} (gate : Gate k) (g : Instruction n) : Bool :=
  decide ((⟨g.arity, g.gate⟩ : Σ a, Gate a) = ⟨k, gate⟩)

end QuantumProgram.CliffordT
