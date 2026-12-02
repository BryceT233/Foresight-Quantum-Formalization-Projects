/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.CnotCancellation
public import FQFP.QuantumProgram.Circuit.Structured

/-!
# Structured native blocks

The small leaf lists are optimization windows. Sequencing and repetition remain syntax;
native-list emission is an explicit compatibility boundary, never needed for costing.
-/

@[expose] public section

namespace QuantumProgram.CliffordT

/-- Structured circuits whose atoms are bounded native instruction blocks. -/
abbrev BlockCircuit (n : ℕ) := StructuredCircuit (List (Instruction n))

namespace BlockCircuit

variable {n : ℕ}

/-- Sequence native blocks without flattening their instructions. -/
def ofBlocks : List (List (Instruction n)) → BlockCircuit n
  | [] => .skip
  | b :: bs => .seq (.gate b) (ofBlocks bs)

/-- Select the original or the CNOT-cancelled version of a leaf. -/
def lowerBlock (optimized : Bool) (b : List (Instruction n)) : List (Instruction n) :=
  if optimized then cancelCnots b else b

/-- Whole-memory semantics without expansion of repeated blocks. -/
noncomputable def toOperator (optimized : Bool) (c : BlockCircuit n) :=
  c.denote (fun b => denote (lowerBlock optimized b))

/-- Count selected native instructions without expanding repetition. -/
def count (optimized : Bool) (select : Instruction n → Bool) (c : BlockCircuit n) : ℕ :=
  c.weightedCost (fun b => (lowerBlock optimized b).countP select)

/-- Optional native list output, for compatibility with the dynamic compiler. -/
def emit (optimized : Bool) (c : BlockCircuit n) : List (Instruction n) :=
  c.expand (lowerBlock optimized)

/-- Emitting a block sequence concatenates precisely its selected native implementations. -/
theorem emit_ofBlocks (optimized : Bool) (bs : List (List (Instruction n))) :
    (ofBlocks bs).emit optimized = (bs.map (lowerBlock optimized)).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg (lowerBlock optimized b ++ ·) ih

/-- Block optimization preserves the exact operator, including global phase. -/
theorem toOperator_optimized (c : BlockCircuit n) : c.toOperator true = c.toOperator false := by
  unfold toOperator
  congr 1
  funext b
  exact (cancelCnots_spec (fun _ => false) b).denote_eq

/-- Repetition and sequencing preserve every selected gate-count inequality. -/
theorem count_optimized_le (select : Instruction n → Bool) (c : BlockCircuit n) :
    c.count true select ≤ c.count false select := by
  induction c with
  | skip => exact le_rfl
  | gate b => exact (cancelCnots_spec select b).countP_le
  | seq p q hp hq => exact Nat.add_le_add hp hq
  | «repeat» k p hp => exact Nat.mul_le_mul_left k hp

/-- A sequence of blocks has the sum of their costs. -/
theorem count_ofBlocks (optimized : Bool) (select : Instruction n → Bool)
    (bs : List (List (Instruction n))) :
    (ofBlocks bs).count optimized select =
      (bs.map (fun b => (lowerBlock optimized b).countP select)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact congrArg ((lowerBlock optimized b).countP select + ·) ih

/-- The native emitter agrees with the structured operator semantics. -/
theorem denote_emit (optimized : Bool) (c : BlockCircuit n) :
    denote (c.emit optimized) = c.toOperator optimized := by
  change StraightLine.denote Instruction.program _ = _
  rw [StraightLine.denote, StraightLine.program, UnitaryProgram.toOperator_sequence,
    ← List.map_reverse, List.map_map]
  rw [emit, StructuredCircuit.denote_expand]
  unfold toOperator
  congr 1
  funext b
  simp only [denote, program, StraightLine.program, UnitaryProgram.toOperator_sequence,
    ← List.map_reverse, List.map_map]

/-- The count is that of the emitted native gates, not an oracle price. -/
theorem count_emit (optimized : Bool) (select : Instruction n → Bool) (c : BlockCircuit n) :
    (c.emit optimized).countP select = c.count optimized select := by
  have h := c.weightedCost_expand (fun g => if select g then (1 : ℕ) else 0)
    (lowerBlock optimized)
  simpa only [emit, count, StraightLine.weightedCost_indicator, smul_eq_mul, mul_one] using h

end BlockCircuit

end QuantumProgram.CliffordT
