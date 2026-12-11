/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Lean.Data.Json.FromToJson.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Interchange format for one cycle of the Shor compiler

The Python evaluator supplies a header and one complete cycle with physical wire numbers.
Both the preparation and arithmetic checkers use this layout and power schedule.
-/

@[expose] public section

namespace QuantumProgram.Shor

/-- The gate fields in the Python IR, before checking its opcode and operands. -/
structure RawGate where
  /-- Native opcode. -/
  op : String
  /-- Physical wire numbers in operand order. -/
  qubits : List Nat
  deriving Lean.FromJson

/-- One complete IR cycle in execution order. -/
structure RawCycle where
  /-- Zero-based cycle index. -/
  roundIndex : Nat
  /-- Index of the repeated-square multiplier. -/
  powerExponent : Nat
  /-- All gates in execution order. -/
  gates : List RawGate

instance : Lean.FromJson RawCycle where
  fromJson? j := return ⟨← j.getObjValAs? Nat "round_idx", ← j.getObjValAs? Nat "power_exp",
    ← j.getObjValAs? (List RawGate) "gates"⟩

/-- Projection of a compiled circuit onto its header and one complete cycle. -/
structure CycleSlice where
  /-- Public modulus. -/
  N : Nat
  /-- Public base. -/
  a : Nat
  /-- Number of little-endian work bits. -/
  workWidth : Nat
  /-- Total number of physical wires, including scratch. -/
  numQubits : Nat
  /-- Recycled control wire. -/
  controlWire : Nat
  /-- Work wires, starting at the least significant bit. -/
  workWires : List Nat
  /-- Number of cycles in the source circuit. -/
  m : Nat
  /-- Complete cycle being checked. -/
  cycle : RawCycle

instance : Lean.FromJson CycleSlice where
  fromJson? j := return ⟨← j.getObjValAs? Nat "N", ← j.getObjValAs? Nat "a",
    ← j.getObjValAs? Nat "n_work", ← j.getObjValAs? Nat "num_qubits",
    ← j.getObjValAs? Nat "ctrl_qubit", ← j.getObjValAs? (List Nat) "work_qubits",
    ← j.getObjValAs? Nat "m", ← j.getObjValAs? RawCycle "cycle"⟩

/-- Repeated modular squaring keeps intermediate numbers small. -/
def roundMultiplier (N a : Nat) : Nat → Nat
  | 0 => a % N
  | k + 1 => let r := roundMultiplier N a k; (r * r) % N

/-- The repeated-square schedule implements the modular power used by Shor. -/
theorem roundMultiplier_eq (N a k : Nat) : roundMultiplier N a k = a ^ (2 ^ k) % N := by
  induction k with
  | zero => simp [roundMultiplier]
  | succ k ih =>
    rw [roundMultiplier, ih, ← Nat.mul_mod, pow_succ (2 : ℕ), pow_mul, pow_two]

/-- Check the public wire layout, modular base and descending-power schedule. -/
def CycleSlice.validCycle (r : CycleSlice) : Bool :=
  decide (2 < r.N ∧ 1 < r.a ∧ r.a < r.N ∧ r.a.Coprime r.N ∧
    r.workWidth = r.N.log2 + 1 ∧ r.workWidth < r.numQubits ∧ r.controlWire = 0 ∧
    r.workWires = (List.range r.workWidth).map Nat.succ ∧
    r.m ≤ 2 * r.workWidth + 4 ∧ r.cycle.roundIndex < r.m ∧
    r.cycle.powerExponent = r.m - 1 - r.cycle.roundIndex)

end QuantumProgram.Shor
