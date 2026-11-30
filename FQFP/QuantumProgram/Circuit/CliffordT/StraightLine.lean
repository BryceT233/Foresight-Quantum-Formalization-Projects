/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT
public import FQFP.QuantumProgram.Circuit.StraightLine

/-!
# Exact semantics of straight-line Clifford+T circuits

The dynamic compiler and straight-line semantics use the same ordered operand embedding.
Two instruction lists with equal operators can replace each other in any straight-line
context and yield the same compiled outputs.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- Place a one-qubit gate on a chosen wire. -/
def Instruction.onWire (gate : Gate 1) (i : Fin n) : Instruction n :=
  ⟨gate, ⟨fun _ => i, Function.injective_of_subsingleton _⟩⟩

/-- Two instructions act on disjoint sets of wires. -/
def Instruction.Disjoint (g h : Instruction n) : Prop := ∀ i j, g.wires i ≠ h.wires j

instance (g h : Instruction n) : Decidable (g.Disjoint h) :=
  inferInstanceAs (Decidable (∀ i j, g.wires i ≠ h.wires j))

/-- Interpret an instruction on its ordered wires in the full memory. -/
noncomputable def Instruction.program (g : Instruction n) : UnitaryProgram (qubitMemory n) :=
  StraightLine.onRegister (fun _ => Qubit) g.wires g.gate.program

/-- The whole-memory operators of disjoint instructions commute. -/
theorem Instruction.Disjoint.commute {g h : Instruction n} (hd : g.Disjoint h) :
    Commute g.program.toOperator h.program.toOperator :=
  StraightLine.commute_onRegister (D := fun _ => Qubit) _ _ hd _ _

/-- Place the instruction on an ordered subregister, preserving its gate name and operand order. -/
def Instruction.reindex {k : ℕ} (r : Fin k ↪ Fin n) (g : Instruction k) : Instruction n :=
  ⟨g.gate, g.wires.trans r⟩

theorem Instruction.toOperator_reindex {k : ℕ} (r : Fin k ↪ Fin n) (g : Instruction k) :
    (g.reindex r).program.toOperator = orderedLift (fun _ => Qubit) r g.program.toOperator :=
  orderedLift_trans (fun _ => Qubit) r g.wires g.gate.program.toOperator

/-- Execute a straight-line circuit in list order. -/
noncomputable def program (gs : List (Instruction n)) : UnitaryProgram (qubitMemory n) :=
  StraightLine.program Instruction.program gs

/-- Operator of a list of instructions, including the identity for the empty list. -/
noncomputable abbrev denote (gs : List (Instruction n)) := (program gs).toOperator

theorem denote_nil : denote ([] : List (Instruction n)) = 1 := rfl

theorem denote_cons (g : Instruction n) (gs : List (Instruction n)) :
    denote (g :: gs) = denote gs * g.program.toOperator :=
  StraightLine.denote_cons Instruction.program g gs

theorem denote_append (xs ys : List (Instruction n)) :
    denote (xs ++ ys) = denote ys * denote xs :=
  StraightLine.denote_append Instruction.program xs ys

/-- Replace an operator-equal segment between an arbitrary prefix and suffix. -/
theorem denote_replace {xs ys : List (Instruction n)} (h : denote xs = denote ys)
    (pre post : List (Instruction n)) :
    denote (pre ++ xs ++ post) = denote (pre ++ ys ++ post) :=
  StraightLine.denote_replace Instruction.program h pre post

/-- Embed and replace an entire native gate block inside a larger circuit. -/
theorem denote_replace_reindex {k : ℕ} (r : Fin k ↪ Fin n) {xs ys : List (Instruction k)}
    (h : denote xs = denote ys) (pre post : List (Instruction n)) :
    denote (pre ++ xs.map (Instruction.reindex r) ++ post) =
      denote (pre ++ ys.map (Instruction.reindex r) ++ post) :=
  StraightLine.denote_replace_onRegister (D := fun _ => Qubit) r Instruction.program
    Instruction.program _ (Instruction.toOperator_reindex r) h pre post

/-- Commuting two disjoint instructions preserves the list operator. -/
theorem denote_swap_of_disjoint {g h : Instruction n} (hd : g.Disjoint h) :
    denote [g, h] = denote [h, g] := by
  simpa only [denote_cons, denote_nil, one_mul] using hd.commute.symm.eq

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

end QuantumProgram.CliffordT
