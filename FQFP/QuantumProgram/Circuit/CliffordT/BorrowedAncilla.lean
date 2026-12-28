/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/MultiControlledNotBorrowedMcNot.lean: specialize the cascade to one borrowed bit.
AxQM/Core/BorrowedMcNotEvolution.lean: lift the bit calculation to exact operator equality.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Logic.Register.BorrowedAncilla
import Mathlib.Algebra.CharP.Two

/-!
# Three-controlled X with one borrowed wire

The four native Toffolis restore the last wire for either initial value. Basis extensionality
proves equality on the entire memory, including superpositions across the two values.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- On four data wires, coherently control the native Toffoli by the first wire. -/
noncomputable def threeControlledX : UnitaryProgram (qubitMemory 4) :=
  .gateHom (S := Qubit ⊗ qubitMemory 3) .whole (Qubit.controlled Gate.toffoli.program.denoteHom)

/-- Only the all-one control pattern toggles the fourth data bit. -/
theorem threeControlledX_basis (r : Fin 4 ↪ Fin n) (x : Fin n → Fin 2) :
    orderedLift (fun _ => Qubit) r threeControlledX.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n
        (Function.update x (r 3) (x (r 0) * (x (r 1) * x (r 2)) + x (r 3))) := by
  change orderedLiftCons Qubit r (Qubit.controlledOp Gate.toffoli.program.toOperator) _ = _
  rw [orderedLiftCons_controlledOp_basis]
  change (if x (r 0) = 0 then _ else
    (Instruction.mk .toffoli ((Fin.succEmb 3).trans r)).program.toOperator _) = _
  rw [toffoli_basis]
  generalize x (r 0) = b
  fin_cases b <;> simp

/-- Three controls, the target and one borrowed wire, in that order. The first pair
of Toffolis contributes an extra flip depending on the borrowed bit. Repeating the pair
cancels that flip and restores the bit. -/
def borrowedThreeControlledX : List (Instruction 5) :=
  let compute : Instruction 5 := ⟨.toffoli, ⟨![1, 2, 4], by decide⟩⟩
  let toggle : Instruction 5 := ⟨.toffoli, ⟨![0, 4, 3], by decide⟩⟩
  [compute, toggle, compute, toggle]

/-- The native cost is exactly four Toffoli instructions and no other gates. -/
theorem borrowedThreeControlledX_cost :
    borrowedThreeControlledX.length = 4 ∧
      borrowedThreeControlledX.countP (Instruction.isGate .toffoli) = 4 := by decide

open scoped Fin.CommRing in
/-- The last qubit is returned coherently for every input of the five-wire circuit. -/
theorem borrowedThreeControlledX_correct :
    RealizesBorrowedSubroutine Fin.castSuccEmb threeControlledX
      (program borrowedThreeControlledX) := by
  change denote borrowedThreeControlledX = _
  apply (registerBasis (ZBasis 2) 5).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, borrowedThreeControlledX, denote_cons,
    denote_nil, one_mul, mul_apply_eq_comp, toffoli_basis, threeControlledX_basis]
  apply congrArg (registerBasis (ZBasis 2) 5)
  funext i
  fin_cases i <;> simp [mul_add, add_assoc, add_left_comm, CharTwo.add_cancel_left]

/-- Any placement of the five wires implements the selected four-wire operator exactly. -/
theorem denote_borrowedThreeControlledX_reindex (r : Fin 5 ↪ Fin n) :
    denote (borrowedThreeControlledX.map (Instruction.reindex r)) =
      orderedLift (fun _ => Qubit) (Fin.castSuccEmb.trans r) threeControlledX.toOperator :=
  (denote_reindex r _).trans (borrowedThreeControlledX_correct.reindex r)

end QuantumProgram.CliffordT
