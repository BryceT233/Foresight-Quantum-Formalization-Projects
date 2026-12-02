/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Relations

/-!
# Computational-basis action of native CNOTs

These identities use the compiler's ordered-register operators. They retain the exact phase,
so linear extension applies to superpositions and to controls entangled with other registers.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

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
    (orderedLift (fun _ => Qubit) r).comp (tensorPowerMemoryEquiv Qubit 1).toStarAlgHom
  change F Qubit.CNOT.hom = _
  rw [Qubit.CNOT_eq_controlled_pauliX]
  change F (Operator.tensor (Operator.outer (ZBasis 2 0) (ZBasis 2 0)) (1 : Operator Qubit) +
    Operator.tensor (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) Qubit.pauliX.asHom.hom) = _
  rw [map_add]
  exact congrArg₂ (· + ·)
    ((orderedLift_tensorPowerMemoryEquiv_tensor r _ (1 : Operator Qubit)).trans
      (by rw [map_one, mul_one]))
    (orderedLift_tensorPowerMemoryEquiv_tensor r _ Qubit.pauliX.asHom.hom)

private theorem site_projector_basis {n : ℕ} (i : Fin n) (b : Fin 2) (x : Fin n → Fin 2) :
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

private theorem site_x_basis {n : ℕ} (i : Fin n) (x : Fin n → Fin 2) :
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

/-- Placing a complete gate list lifts its operator through the same ordered register. -/
theorem denote_reindex {k n : ℕ} (r : Fin k ↪ Fin n) (gs : List (Instruction k)) :
    denote (gs.map (Instruction.reindex r)) = orderedLift (fun _ => Qubit) r (denote gs) :=
  StraightLine.denote_map Instruction.program Instruction.program (Instruction.reindex r)
    (orderedLift (fun _ => Qubit) r).toMonoidHom (Instruction.toOperator_reindex r) gs

end QuantumProgram.CliffordT
