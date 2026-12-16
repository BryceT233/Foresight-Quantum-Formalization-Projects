/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT
public import FQFP.QuantumProgram.Circuit.CliffordT.Optimize
public import FQFP.QuantumProgram.Circuit.CliffordT.Structured
public import FQFP.QuantumProgram.Circuit.Compilation.StraightLine

/-!
# Compilation of straight-line Clifford+T circuits

Operator identities imply equality of the compiled terminal kernels.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- The compiled list pulls each postcondition back through its exact unitary channel. -/
theorem wp_compile_ofList (gs : List (Instruction n)) (B : Assertion ℤ (qubitMemory n)) (σ : ℤ) :
    wp (Circuit.compile (.ofList gs)) B σ = (program gs).toChannel.pullbackEffect (B σ) :=
  StraightLine.wp_compile_ofList (D := fun _ => Qubit) (operands := Instruction.operands)
    (fun g => g.gate.program) (fun _ => Readout.interpret) gs B σ

/-- Operator-equal lists give identical terminal outputs for every classical-quantum input. -/
theorem outputKernel_compile_eq_of_denote_eq {xs ys : List (Instruction n)}
    (h : denote xs = denote ys) :
    (Circuit.compile (.ofList xs)).outputKernel = (Circuit.compile (.ofList ys)).outputKernel :=
  StraightLine.outputKernel_compile_eq_of_denote_eq (D := fun _ => Qubit)
    (operands := Instruction.operands) (fun g => g.gate.program) (fun _ => Readout.interpret) h

/-- The T count of the optimized circuit is bounded by the original T count. -/
theorem count_t_optimize_le (gs : List (Instruction n)) :
    Circuit.count (.ofList (optimize gs)) .t ≤ Circuit.count (.ofList gs) .t := by
  simpa only [Circuit.count, DynamicCircuit.gateCountBound_ofList] using
    (optimize_spec gs).countP_le

/-- Compiling after optimization preserves all terminal classical-quantum outputs. -/
theorem outputKernel_compile_optimize (gs : List (Instruction n)) :
    (Circuit.compile (.ofList (optimize gs))).outputKernel =
      (Circuit.compile (.ofList gs)).outputKernel :=
  outputKernel_compile_eq_of_denote_eq (denote_optimize gs)

/-- Optimize a native block before placing it on any ordered wires of a larger circuit. -/
theorem outputKernel_compile_optimize_reindex {k : ℕ} (r : Fin k ↪ Fin n)
    (gs : List (Instruction k)) (pre post : List (Instruction n)) :
    (Circuit.compile (.ofList
      (pre ++ (optimize gs).map (Instruction.reindex r) ++ post))).outputKernel =
      (Circuit.compile (.ofList (pre ++ gs.map (Instruction.reindex r) ++ post))).outputKernel :=
  outputKernel_compile_eq_of_denote_eq (denote_replace_reindex r (denote_optimize gs) pre post)

/-- Fusing two T gates produces one S and saves exactly two T gates in any context. -/
theorem fuse_t_pair (i : Fin n) (pre post : List (Instruction n)) :
    let pair := [Instruction.onWire .t i, .onWire .t i]
    optimize pair = [.onWire .s i] ∧
      Circuit.count (.ofList (pre ++ pair ++ post)) .t =
        Circuit.count (.ofList (pre ++ optimize pair ++ post)) .t + 2 := by
  dsimp only
  have he : optimize [.onWire .t i, .onWire .t i] = [.onWire .s i] := optimize_pair rfl
  refine ⟨he, ?_⟩
  rw [he]
  exact DynamicCircuit.gateCountBound_replace_ofList (Instruction.isGate .t) rfl pre post

namespace BlockCircuit

/-- Replacing blocks preserves compiled terminal outputs for all input states. -/
theorem outputKernel_emit (c : BlockCircuit n) :
    (Circuit.compile (.ofList (c.emit true))).outputKernel =
      (Circuit.compile (.ofList (c.emit false))).outputKernel :=
  outputKernel_compile_eq_of_denote_eq
    ((c.denote_emit true).trans (c.toOperator_optimized.trans (c.denote_emit false).symm))

end BlockCircuit

end QuantumProgram.CliffordT
