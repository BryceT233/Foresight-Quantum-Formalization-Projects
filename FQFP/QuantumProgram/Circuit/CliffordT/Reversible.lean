/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Reversible.Basic
public import FQFP.QuantumProgram.Circuit.CliffordT.BorrowedAncilla

/-!
# Lifting reversible bit programs to native quantum instructions

Each emitted instruction has to act exactly on computational basis vectors.
This excludes input-dependent phase changes, so truth table equality suffices
for operator equality, including on inputs entangled with the borrowed wires.
-/

@[expose] public section

open CategoryTheory Qudit

namespace QuantumProgram.CliffordT

variable {α : Type*} {n d : ℕ}

/-- The native instruction realizes the given bit operation with phase one. -/
def ImplementsBitStep (emit : α → Instruction n) (step : α → (Fin n → Fin 2) → Fin n → Fin 2) :
    Prop :=
  ∀ g x, (emit g).program.toOperator (registerBasis (ZBasis 2) n x) =
    registerBasis (ZBasis 2) n (step g x)

namespace ImplementsBitStep

variable {emit : α → Instruction n} {step : α → (Fin n → Fin 2) → Fin n → Fin 2}

/-- Compiling each step of the list gives the Boolean result on every basis vector. -/
theorem apply_basis (h : ImplementsBitStep emit step) (gs : List α) (x : Fin n → Fin 2) :
    denote (gs.map emit) (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Reversible.run step gs x) := by
  induction gs generalizing x with
  | nil => rw [List.map_nil, denote_nil, one_apply_eq_self, Reversible.run_nil]
  | cons g gs ih =>
    rw [List.map_cons, denote_cons, mul_apply_eq_comp, h, ih, Reversible.run_cons]

/-- Truth table verification proves full operator equality, with no phase ambiguity. -/
theorem denote_eq (h : ImplementsBitStep emit step) (gs : List α)
    (U : Operator (qubitMemory n))
    (hu : ∀ x, U (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Reversible.run step gs x)) :
    denote (gs.map emit) = U := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  exact (h.apply_basis gs x).trans (hu x).symm

/-- Two lists computing the same Boolean function implement the same quantum channel. -/
theorem toChannel_eq {β : Type*} {emit' : β → Instruction n}
    {step' : β → (Fin n → Fin 2) → Fin n → Fin 2} (h : ImplementsBitStep emit step)
    (h' : ImplementsBitStep emit' step') {gs : List α} {gs' : List β}
    (he : ∀ x, Reversible.run step gs x = Reversible.run step' gs' x) :
    (program (gs.map emit)).toChannel = (program (gs'.map emit')).toChannel := by
  apply UnitaryProgram.toChannel_eq_of_toOperator_eq
  exact h.denote_eq gs _ fun x => (h'.apply_basis gs' x).trans
    (congrArg (registerBasis (ZBasis 2) n) (he x).symm)

/-- Verify a gate list with borrowed wires by checking its Boolean action on all words. -/
theorem realizesBorrowedSubroutine (h : ImplementsBitStep emit step) (gs : List α)
    (r : Fin d ↪ Fin n) (U : UnitaryProgram (qubitMemory d))
    (hu : ∀ x, orderedLift (fun _ => Qubit) r U.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Reversible.run step gs x)) :
    RealizesBorrowedSubroutine r U (program (gs.map emit)) :=
  h.denote_eq gs _ hu

end ImplementsBitStep

/-- Native X is a phase-free NOT. -/
theorem implementsBitStep_x :
    ImplementsBitStep (fun r : Fin 1 ↪ Fin n => Instruction.mk .x r)
      (fun r x => Function.update x (r 0) (x (r 0) + 1)) :=
  x_basis

/-- Native CNOT adds the first bit to the second. -/
theorem implementsBitStep_cnot :
    ImplementsBitStep (fun r : Fin 2 ↪ Fin n => Instruction.mk .cnot r)
      (fun r x => Function.update x (r 1) (x (r 0) + x (r 1))) :=
  cnot_basis

/-- Native Toffoli agrees exactly with its reversible Boolean semantics. -/
theorem implementsBitStep_toffoli :
    ImplementsBitStep (fun r : Fin 3 ↪ Fin n => Instruction.mk .toffoli r) Reversible.toffoli :=
  toffoli_basis

end QuantumProgram.CliffordT
