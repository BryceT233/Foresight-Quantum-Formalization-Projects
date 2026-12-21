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

/-!
# Three-controlled X with one borrowed wire

The four native Toffolis restore the last wire for either initial value. Basis extensionality
proves equality on the entire memory, including superpositions across the two values.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- A coherent control on an ordered selection tests its first wire and acts on the rest. -/
theorem orderedLift_controlledOp_basis {k : ℕ} (r : Fin (k + 1) ↪ Fin n)
    (U : Operator (qubitMemory k)) (x : Fin n → Fin 2) :
    orderedLift (fun _ => Qubit) r (Qubit.controlledOp U) (registerBasis (ZBasis 2) n x) =
      if x (r 0) = 0 then registerBasis (ZBasis 2) n x
      else orderedLift (fun _ => Qubit) ((Fin.succEmb k).trans r) U
        (registerBasis (ZBasis 2) n x) := by
  let s : Fin 1 ↪ Fin n := ⟨fun _ => r 0, Function.injective_of_subsingleton _⟩
  let P := Operator.outer (ZBasis 2 1) (ZBasis 2 1)
  have hc := commute_orderedLift (fun _ => Qubit) s ((Fin.succEmb k).trans r)
    (fun _ i e => Fin.succ_ne_zero i (r.injective e.symm))
    ((Register.site (fun _ => Qubit) (0 : Fin 1)).liftOperator P) U
  erw [orderedLift_site (fun _ => Qubit) s] at hc
  erw [Qubit.controlledOp, map_add, orderedLift_tensor, orderedLift_tensor, map_one, mul_one,
    hc.eq, LinearMap.add_apply, mul_apply_eq_comp, site_projector_basis, site_projector_basis,
    map_smul]
  generalize x (r 0) = b
  fin_cases b <;> simp

private theorem triple_tensor_pair (A : Operator Qubit) (B : Operator (Qubit ⊗ Qubit)) :
    tripleOperatorEquiv Qubit (Operator.tensor A B) =
      Operator.tensor A (firstPairOp Qubit 0 B) := by
  let F := (tripleOperatorEquiv Qubit).toLinearMap.comp
    (Operator.tensorBilinear Qubit (Qubit ⊗ Qubit) A)
  let G := (Operator.tensorBilinear Qubit (qubitMemory 2) A).comp
    (firstPairOp Qubit 0).toAlgHom.toLinearMap
  suffices h : F = G from LinearMap.congr_fun h B
  apply Operator.tensor_ext
  intro X Y
  change tripleOperatorEquiv Qubit (Operator.tensor A (Operator.tensor X Y)) =
    Operator.tensor A (firstPairOp Qubit 0 (Operator.tensor X Y))
  rw [show firstPairOp Qubit 0 (Operator.tensor X Y) = _ from
    Superoperator.relabel_assoc_tensor X Y (1 : Operator (𝟙_ Qudit))]
  apply (registerBasis (ZBasis 2) 3).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, registerBasis_apply]
  change A (ZBasis 2 (x 0)) ⊗ₜ[ℂ] (X (ZBasis 2 (x 1)) ⊗ₜ[ℂ]
    (Y ((1 : ℂ) • ZBasis 2 (x 2)) ⊗ₜ[ℂ] (1 : ℂ))) =
    A (ZBasis 2 (x 0)) ⊗ₜ[ℂ] (X (ZBasis 2 (x 1)) ⊗ₜ[ℂ]
    (Y (ZBasis 2 (x 2)) ⊗ₜ[ℂ] (1 : ℂ)))
  rw [one_smul]

/-- The native three-wire gate is exactly a controlled native CNOT on tensor memory. -/
theorem toffoli_eq_controlled_cnot :
    Gate.toffoli.program.toOperator = Qubit.controlledOp Gate.cnot.program.toOperator := by
  change tripleOperatorEquiv Qubit (Qubit.controlledOp Qubit.CNOT.hom) =
    Qubit.controlledOp (firstPairOp Qubit 0 Qubit.CNOT.hom)
  rw [Qubit.controlledOp, Qubit.controlledOp, map_add, triple_tensor_pair, triple_tensor_pair,
    map_one]
  rfl

/-- A Toffoli adds the product of its two control bits to its target, with no phase change. -/
theorem toffoli_basis (r : Fin 3 ↪ Fin n) (x : Fin n → Fin 2) :
    (Instruction.mk .toffoli r).program.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n
        (Function.update x (r 2) (x (r 0) * x (r 1) + x (r 2))) := by
  change orderedLift (fun _ => Qubit) r Gate.toffoli.program.toOperator _ = _
  erw [toffoli_eq_controlled_cnot, orderedLift_controlledOp_basis (k := 2)]
  change (if x (r 0) = 0 then _ else
    (Instruction.mk .cnot ((Fin.succEmb 2).trans r)).program.toOperator _) = _
  rw [cnot_basis]
  generalize x (r 0) = b
  fin_cases b <;> simp

/-- On four data wires, coherently control the native Toffoli by the first wire. -/
noncomputable def threeControlledX : UnitaryProgram (qubitMemory 4) :=
  .gateHom (S := Qubit ⊗ qubitMemory 3) .whole (Qubit.controlled Gate.toffoli.program.denoteHom)

/-- Only the all-one control pattern toggles the fourth data bit. -/
theorem threeControlledX_basis (r : Fin 4 ↪ Fin n) (x : Fin n → Fin 2) :
    orderedLift (fun _ => Qubit) r threeControlledX.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n
        (Function.update x (r 3) (x (r 0) * (x (r 1) * x (r 2)) + x (r 3))) := by
  change orderedLift (fun _ => Qubit) r (Qubit.controlledOp Gate.toffoli.program.toOperator)
    _ = _
  erw [orderedLift_controlledOp_basis (k := 3)]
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
  have cancel : ∀ a b : Fin 2, a + (a + b) = b := by decide
  funext i
  have toggle : ∀ a b t : Fin 2, a + (b + a + t) = b + t := by decide
  fin_cases i <;> simp [cancel, mul_add, toggle]

/-- Any placement of the five wires implements the selected four-wire operator exactly. -/
theorem denote_borrowedThreeControlledX_reindex (r : Fin 5 ↪ Fin n) :
    denote (borrowedThreeControlledX.map (Instruction.reindex r)) =
      orderedLift (fun _ => Qubit) (Fin.castSuccEmb.trans r) threeControlledX.toOperator :=
  (denote_reindex r _).trans (borrowedThreeControlledX_correct.reindex r)

end QuantumProgram.CliffordT
