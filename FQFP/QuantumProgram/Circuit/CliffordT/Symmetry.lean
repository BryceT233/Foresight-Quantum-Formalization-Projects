/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Circuit.StraightLine.Fusion

/-!
# Cancellation modulo symmetries of native operands
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.CliffordT

variable {n : ℕ}

private noncomputable abbrev oneProjector := Operator.outer (ZBasis 2 1) (ZBasis 2 1)

private theorem local_toffoli :
    (Qubit.controlled Qubit.CNOT).hom = 1 +
      Operator.tensor oneProjector (Operator.tensor oneProjector
        (Qubit.pauliX.asHom.hom - 1)) := by
  apply ((ZBasis 2).tensorProduct ((ZBasis 2).tensorProduct (ZBasis 2))).toBasis.ext
  rintro ⟨i, j, k⟩
  rw [Qubit.CNOT_eq_controlled_pauliX]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply,
    LinearMap.add_apply, one_apply_eq_self]
  rw [Qubit.controlled_basis, Qubit.controlled_basis, Operator.tensor_apply,
    Operator.tensor_apply, LinearMap.sub_apply, one_apply_eq_self]
  fin_cases i <;> fin_cases j <;> simp [oneProjector, Operator.outer_apply, TensorProduct.tmul_sub]

private theorem triple_tensor (A B C : Operator Qubit) :
    tripleOperatorEquiv Qubit (Operator.tensor A (Operator.tensor B C)) =
      Operator.tensor A (Operator.tensor B (Operator.tensor C (1 : Operator (𝟙_ Qudit)))) := by
  apply (registerBasis (ZBasis 2) 3).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, registerBasis_apply]
  change A (ZBasis 2 (x 0)) ⊗ₜ[ℂ] (B (ZBasis 2 (x 1)) ⊗ₜ[ℂ]
    (C ((1 : ℂ) • ZBasis 2 (x 2)) ⊗ₜ[ℂ] (1 : ℂ))) =
    A (ZBasis 2 (x 0)) ⊗ₜ[ℂ] (B (ZBasis 2 (x 1)) ⊗ₜ[ℂ]
    (C (ZBasis 2 (x 2)) ⊗ₜ[ℂ] (1 : ℂ)))
  rw [one_smul]

private theorem placed_toffoli (r : Fin 3 ↪ Fin n) :
    (Instruction.mk .toffoli r).program.toOperator = 1 +
      (Register.site (fun _ => Qubit) (r 0)).liftOperator oneProjector *
      ((Register.site (fun _ => Qubit) (r 1)).liftOperator oneProjector *
      (Register.site (fun _ => Qubit) (r 2)).liftOperator (Qubit.pauliX.asHom.hom - 1)) := by
  let F : Operator (Qubit ⊗ (Qubit ⊗ Qubit)) →⋆ₐ[ℂ] Operator (qubitMemory n) :=
    (orderedLift (fun _ => Qubit) r).comp (tripleOperatorEquiv Qubit).toStarAlgHom
  change F (Qubit.controlled Qubit.CNOT).hom = _
  rw [local_toffoli, map_add, map_one]
  refine congrArg (1 + ·) ((congrArg (orderedLift (fun _ => Qubit) r)
    (triple_tensor oneProjector oneProjector (Qubit.pauliX.asHom.hom - 1))).trans ?_)
  let s := (Fin.succEmb 2).trans r
  let t := (Fin.succEmb 1).trans s
  let X := Qubit.pauliX.asHom.hom - 1
  refine (orderedLift_tensor (fun _ => Qubit) r oneProjector
    (Operator.tensor oneProjector (Operator.tensor X (1 : Operator (𝟙_ Qudit))))).trans ?_
  refine congrArg (_ * ·) ((orderedLift_tensor (fun _ => Qubit) s oneProjector
    (Operator.tensor X (1 : Operator (𝟙_ Qudit)))).trans ?_)
  exact congrArg (_ * ·) ((orderedLift_tensor (fun _ => Qubit) t X 1).trans
    (by rw [map_one, mul_one]; rfl))

/-- Exchange just the controls, leaving the third operand fixed. -/
def reverseControls (r : Fin 3 ↪ Fin n) := (Equiv.swap (0 : Fin 3) 1).toEmbedding.trans r

/-- Exchanging the controls preserves the complete Toffoli operator. -/
theorem toffoli_reverseControls (r : Fin 3 ↪ Fin n) :
    (Instruction.mk .toffoli (reverseControls r)).program.toOperator =
      (Instruction.mk .toffoli r).program.toOperator := by
  rw [placed_toffoli, placed_toffoli, ← mul_assoc, ← mul_assoc]
  have hc := (Register.disjoint_site (fun _ => Qubit)
    (r.injective.ne (by decide : (0 : Fin 3) ≠ 1))).commute_liftOperator
      oneProjector oneProjector
  rw [hc.eq]
  rfl

/-- A second presentation of an involution by its operand symmetry. -/
def Instruction.symmetric? : Instruction n → Option (Instruction n)
  | ⟨.swap, r⟩ => some ⟨.swap, Parametric.reverseWires r⟩
  | ⟨.toffoli, r⟩ => some ⟨.toffoli, reverseControls r⟩
  | _ => none

theorem Instruction.symmetric?_mul {g h : Instruction n} (hit : g.symmetric? = some h) :
    h.program.toOperator * g.program.toOperator = 1 := by
  obtain ⟨gate, r⟩ := g
  cases gate <;> cases hit
  · rw [toOperator_swap, Parametric.wireSwapOperator_reverse, ← toOperator_swap, swap_mul_self]
  · rw [toffoli_reverseControls, toffoli_mul_self]

/-- Cancel across commuting gates without changing the operand order of unmatched gates. -/
def cancelSymmetric? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  g.symmetric?.bind fun h =>
    StraightLine.fuseFirst? (fun j => if j = h then some [] else none) g.canPass xs

theorem cancelSymmetric?_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : cancelSymmetric? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys (g :: xs) := by
  obtain ⟨h, he, hf⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨mid, tail, rfl, rfl, comm⟩ := StraightLine.fuseFirst?_eq_split hf
  have pair : StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) [] [g, h] :=
    ⟨by rw [StraightLine.denote_nil, StraightLine.denote_pair, Instruction.symmetric?_mul he],
      by simp, Nat.zero_le _⟩
  exact pair.fuse_pair (fun j hj => Instruction.commute_of_canPass (comm j hj))

theorem weightedCost_cancelSymmetric_le (price : Instruction n → ℕ)
    (g : Instruction n) (xs ys : List (Instruction n)) (hit : cancelSymmetric? g xs = some ys) :
    StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price (g :: xs) := by
  obtain ⟨h, _, hf⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨mid, tail, rfl, rfl, _⟩ := StraightLine.fuseFirst?_eq_split hf
  exact StraightLine.cost_fuse_pair_le (StraightLine.weightedCost_append price)
    (Nat.zero_le _)

end QuantumProgram.CliffordT
