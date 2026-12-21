/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine

/-!
# Exact subroutines with borrowed ancillas

The caller supplies just the data placement. All other wires are available in arbitrary
states and must be returned coherently. Whole-memory operator equality also fixes the phase
between branches with different initial workspace values.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram

variable {d n m : ℕ}

/-- The implementation acts as the specified unitary on the data, with identity on every
other wire. There is no initialization or separability assumption on borrowed wires. -/
def RealizesBorrowedSubroutine (data : Fin d ↪ Fin n) (U : UnitaryProgram (qubitMemory d))
    (impl : UnitaryProgram (qubitMemory n)) : Prop :=
  impl.toOperator = orderedLift (fun _ => Qubit) data U.toOperator

namespace RealizesBorrowedSubroutine

variable {data : Fin d ↪ Fin n} {U : UnitaryProgram (qubitMemory d)}
    {impl : UnitaryProgram (qubitMemory n)}

/-- Borrowing remains valid when the whole implementation is placed in a larger memory. -/
theorem reindex (h : RealizesBorrowedSubroutine data U impl) (r : Fin n ↪ Fin m) :
    RealizesBorrowedSubroutine (data.trans r) U
      (StraightLine.onRegister (fun _ => Qubit) r impl) :=
  (congrArg (orderedLift (fun _ => Qubit) r) h).trans
    (orderedLift_trans (fun _ => Qubit) r data U.toOperator).symm

/-- Arbitrary joint operations on wires outside the data commute with the implementation. -/
theorem commute (h : RealizesBorrowedSubroutine data U impl) (work : Fin m ↪ Fin n)
    (hd : ∀ i j, data i ≠ work j) (A : Operator (qubitMemory m)) :
    Commute impl.toOperator (orderedLift (fun _ => Qubit) work A) := by
  rw [show impl.toOperator = _ from h]
  exact commute_orderedLift (fun _ => Qubit) data work hd _ _

/-- The implementation and ideal operation agree on every joint input with a reference. -/
theorem withReference (h : RealizesBorrowedSubroutine data U impl) {R : Qudit}
    (v : (qubitMemory n ⊗ R).state) :
    Operator.tensor impl.toOperator (1 : Operator R) v =
      Operator.tensor (orderedLift (fun _ => Qubit) data U.toOperator) (1 : Operator R) v :=
  congrArg (fun A => Operator.tensor A (1 : Operator R) v) h

/-- The induced channel agrees on arbitrary mixed inputs as well. -/
theorem toChannel_eq (h : RealizesBorrowedSubroutine data U impl) :
    impl.toChannel = (StraightLine.onRegister (fun _ => Qubit) data U).toChannel :=
  UnitaryProgram.toChannel_eq_of_toOperator_eq h

end RealizesBorrowedSubroutine

end QuantumProgram
