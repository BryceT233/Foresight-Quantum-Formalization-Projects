/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Relations
public import FQFP.QuantumProgram.Register.OrderedHomogeneous
import Mathlib.Algebra.CharP.Two

/-!
# Computational-basis action of native X, CNOT and Toffoli gates

These identities use the compiler's ordered-register operators. They retain the exact phase,
so linear extension applies to superpositions and to controls entangled with other registers.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.CliffordT

/-- The placed CNOT is a sum of its two control-projector branches. -/
theorem toOperator_cnot {n : ℕ} (r : Fin 2 ↪ Fin n) :
    (Instruction.mk .cnot r).program.toOperator =
      (Register.site (fun _ => Qubit) (r 0)).liftOperator
        (Operator.outer (ZBasis 2 0) (ZBasis 2 0)) +
      (Register.site (fun _ => Qubit) (r 0)).liftOperator
        (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) *
      (Register.site (fun _ => Qubit) (r 1)).liftOperator Qubit.pauliX.asHom.hom := by
  let F : Operator (Qubit ⊗ Qubit) →⋆ₐ[ℂ] Operator (qubitMemory n) :=
    (orderedLift (fun _ => Qubit) r).comp (firstPairOp Qubit 0)
  change F Qubit.CNOT.hom = _
  rw [Qubit.CNOT_eq_controlled_pauliX]
  change F (Operator.tensor (Operator.outer (ZBasis 2 0) (ZBasis 2 0)) (1 : Operator Qubit) +
    Operator.tensor (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) Qubit.pauliX.asHom.hom) = _
  rw [map_add]
  exact congrArg₂ (· + ·)
    ((orderedLift_firstPairOp_tensor r _ (1 : Operator Qubit)).trans
      (by rw [map_one, mul_one]))
    (orderedLift_firstPairOp_tensor r _ Qubit.pauliX.asHom.hom)

/-- A single-site basis projector selects precisely the words with the given bit. -/
theorem site_projector_basis {n : ℕ} (i : Fin n) (b : Fin 2) (x : Fin n → Fin 2) :
    (Register.site (fun _ => Qubit) i).liftOperator (Operator.outer (ZBasis 2 b) (ZBasis 2 b))
      (registerBasis (ZBasis 2) n x) =
      (if x i = b then (1 : ℂ) else 0) • registerBasis (ZBasis 2) n x := by
  rw [registerBasis_apply]
  refine (congrArg (fun U : Operator (qubitMemory n) => U
    (registerProductState (fun _ => Qubit) (fun j => UnitState.ofBasis (ZBasis 2) (x j))).val)
    (Register.liftOperator_hom (Register.site (fun _ => Qubit) i)
      (ofHom (Operator.outer (ZBasis 2 b) (ZBasis 2 b))))).trans ?_
  exact Register.liftHom_site_productState_eigen (fun _ => Qubit) i
    (ofHom (Operator.outer (ZBasis 2 b) (ZBasis 2 b)))
    (fun j => UnitState.ofBasis (ZBasis 2) (x j)) (z := if x i = b then 1 else 0) (by
      change Operator.outer (ZBasis 2 b) (ZBasis 2 b) (ZBasis 2 (x i)) = _
      by_cases h : x i = b
      · simp [Operator.outer_apply, h]
      · simp [Operator.outer_apply, (ZBasis 2).inner_eq_zero (Ne.symm h), h])

/-- A placed Pauli X flips its computational basis bit. -/
theorem site_x_basis {n : ℕ} (i : Fin n) (x : Fin n → Fin 2) :
    (Register.site (fun _ => Qubit) i).liftOperator Qubit.pauliX.asHom.hom
      (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Function.update x i (x i + 1)) := by
  simp only [registerBasis_apply, Register.liftOperator_hom]
  rw [Register.liftHom_site_productState]
  congr 2
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    apply Subtype.ext
    change Qubit.pauliX.asHom (ZBasis 2 (x i)) = ZBasis 2 (x i + 1)
    simpa only [add_comm] using Qubit.pauliX_basis (x i)
  · simp [Function.update_of_ne h]

/-- A native X updates exactly its target bit, with no phase change. -/
theorem x_basis {n : ℕ} (w : Fin 1 ↪ Fin n) (x : Fin n → Fin 2) :
    (Instruction.mk .x w).program.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Function.update x (w 0) (x (w 0) + 1)) := by
  change (StraightLine.singleSiteLift (fun _ => Qubit) w Qubit.pauliX)
    (registerBasis (ZBasis 2) n x) = _
  rw [show StraightLine.singleSiteLift (fun _ => Qubit) w Qubit.pauliX = _ from
    orderedLift_site (fun _ => Qubit) w 0 Qubit.pauliX.asHom.hom, site_x_basis]

/-- A native CNOT updates exactly its target basis bit, with no phase change. -/
theorem cnot_basis {n : ℕ} (r : Fin 2 ↪ Fin n) (x : Fin n → Fin 2) :
    (Instruction.mk .cnot r).program.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n (Function.update x (r 1) (x (r 0) + x (r 1))) := by
  have hd : r 0 ≠ r 1 := r.injective.ne (by decide)
  have hc := (Register.disjoint_site (fun _ => Qubit) hd).commute_liftOperator
    (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) Qubit.pauliX.asHom.hom
  rw [toOperator_cnot, hc.eq, LinearMap.add_apply, mul_apply_eq_comp,
    site_projector_basis, site_projector_basis, map_smul]
  generalize x (r 0) = b
  fin_cases b
  · simp [site_x_basis]
  · simp [site_x_basis, add_comm]

/-- A coherent control on an ordered selection tests its first wire and acts on the rest. -/
theorem orderedLiftCons_controlledOp_basis {n k : ℕ} (r : Fin (k + 1) ↪ Fin n)
    (U : Operator (qubitMemory k)) (x : Fin n → Fin 2) :
    orderedLiftCons Qubit r (Qubit.controlledOp U) (registerBasis (ZBasis 2) n x) =
      if x (r 0) = 0 then registerBasis (ZBasis 2) n x
      else orderedLift (fun _ => Qubit) ((Fin.succEmb k).trans r) U
        (registerBasis (ZBasis 2) n x) := by
  have hc := (Operator.commute_tensor_one_one_tensor
    (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) U).map (orderedLiftCons Qubit r)
  simp only [orderedLiftCons_tensor, map_one, one_mul, mul_one] at hc
  simp only [Qubit.controlledOp, map_add, orderedLiftCons_tensor, map_one, mul_one, hc.eq,
    LinearMap.add_apply, mul_apply_eq_comp, site_projector_basis, map_smul]
  generalize x (r 0) = b
  fin_cases b <;> simp

/-- Basis action for a control expressed through the general register lift. -/
theorem orderedLift_controlledOp_basis {n k : ℕ} (r : Fin (k + 1) ↪ Fin n)
    (U : Operator (qubitMemory k)) (x : Fin n → Fin 2) :
    orderedLift (fun _ => Qubit) r (Qubit.controlledOp U) (registerBasis (ZBasis 2) n x) =
      if x (r 0) = 0 then registerBasis (ZBasis 2) n x
      else orderedLift (fun _ => Qubit) ((Fin.succEmb k).trans r) U
        (registerBasis (ZBasis 2) n x) :=
  orderedLiftCons_controlledOp_basis r U x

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
theorem toffoli_basis {n : ℕ} (r : Fin 3 ↪ Fin n) (x : Fin n → Fin 2) :
    (Instruction.mk .toffoli r).program.toOperator (registerBasis (ZBasis 2) n x) =
      registerBasis (ZBasis 2) n
        (Function.update x (r 2) (x (r 0) * x (r 1) + x (r 2))) := by
  change orderedLiftCons Qubit r Gate.toffoli.program.toOperator _ = _
  rw [toffoli_eq_controlled_cnot, orderedLiftCons_controlledOp_basis]
  change (if x (r 0) = 0 then _ else
    (Instruction.mk .cnot ((Fin.succEmb 2).trans r)).program.toOperator _) = _
  rw [cnot_basis]
  generalize x (r 0) = b
  fin_cases b <;> simp

open scoped Fin.CommRing in
/-- Conjugating a control X by CNOT flips both operands, with no phase change. -/
theorem denote_cnot_control_x_cnot {n : ℕ} (r : Fin 2 ↪ Fin n) :
    denote [⟨.cnot, r⟩, ⟨.x, Parametric.controlWire r⟩, ⟨.cnot, r⟩] =
      denote [⟨.x, Parametric.controlWire r⟩, ⟨.x, Parametric.targetWire r⟩] := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, denote_cons, denote_nil, one_mul, mul_apply_eq_comp,
    cnot_basis, x_basis]
  apply congrArg (registerBasis (ZBasis 2) n)
  change Function.update (Function.update (Function.update x (r 1) _) (r 0) _) (r 1) _ =
    Function.update (Function.update x (r 0) _) (r 1) _
  have hn : r 0 ≠ r 1 := r.injective.ne (by decide)
  funext i
  by_cases ht : i = r 1 <;> by_cases hc : i = r 0 <;>
    simp [Parametric.controlWire, Parametric.targetWire, ht, hc, hn, Ne.symm hn,
      add_comm, add_left_comm, CharTwo.add_cancel_left]

/-- Placing a complete gate list lifts its operator through the same ordered register. -/
theorem denote_reindex {k n : ℕ} (r : Fin k ↪ Fin n) (gs : List (Instruction k)) :
    denote (gs.map (Instruction.reindex r)) = orderedLift (fun _ => Qubit) r (denote gs) :=
  StraightLine.denote_map Instruction.program Instruction.program (Instruction.reindex r)
    (orderedLift (fun _ => Qubit) r).toMonoidHom (Instruction.toOperator_reindex r) gs

end QuantumProgram.CliffordT
