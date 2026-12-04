/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.UnitaryEvolution
public import FQFP.CQM.Qudit.State.Pure.Qubit

/-!
# Hamiltonian evolution controlled by a qubit

The two diagonal blocks evolve independently. In particular the Hamiltonian supported on
control one rotates the target on that branch and fixes the entire control-zero subspace.
-/

@[expose] public section

open CategoryTheory MonoidalCategory NormedSpace
open scoped TensorProduct

namespace Qudit.Qubit

noncomputable section

variable {H : Qudit}

/-- The operator acting by the given pair of target operators in the two control blocks. -/
def blockDiagonalOp (A : Operator H × Operator H) : Operator (Qubit ⊗ H) :=
  Operator.tensor (Operator.outer (ZBasis 2 0) (ZBasis 2 0)) A.1 +
  Operator.tensor (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) A.2

/-- A basis control selects its corresponding diagonal block. -/
lemma blockDiagonalOp_basis (A : Operator H × Operator H) (i : Fin 2) (w : H.state) :
    blockDiagonalOp A (ZBasis 2 i ⊗ₜ[ℂ] w) =
      ZBasis 2 i ⊗ₜ[ℂ] (if i = 0 then A.1 w else A.2 w) := by
  fin_cases i <;> simp [blockDiagonalOp, Operator.outer_apply]

/-- Joint operators are determined by their actions on both control bits with arbitrary targets. -/
lemma control_operator_ext {A B : Operator (Qubit ⊗ H)}
    (h : ∀ (i : Fin 2) (w : H.state), A (ZBasis 2 i ⊗ₜ[ℂ] w) = B (ZBasis 2 i ⊗ₜ[ℂ] w)) :
    A = B := congrArg (·.hom) (control_basis_ext (f := ofHom A) (g := ofHom B) h)

/-- The block diagonal star-algebra map associated to a computational control qubit. -/
def blockDiagonalHom (H : Qudit) : Operator H × Operator H →⋆ₐ[ℂ] Operator (Qubit ⊗ H) where
  toFun := blockDiagonalOp
  map_zero' := by
    apply control_operator_ext
    intro i w
    simp [blockDiagonalOp_basis]
  map_one' := by
    apply control_operator_ext
    intro i w
    simp [blockDiagonalOp_basis]
  map_add' A B := by
    apply control_operator_ext
    intro i w
    simp only [LinearMap.add_apply, blockDiagonalOp_basis, Prod.fst_add, Prod.snd_add]
    split <;> simp [TensorProduct.tmul_add]
  map_mul' A B := by
    apply control_operator_ext
    intro i w
    simp only [mul_apply_eq_comp, blockDiagonalOp_basis, Prod.fst_mul, Prod.snd_mul]
    split <;> rfl
  commutes' z := by
    apply control_operator_ext
    intro i w
    simp [Algebra.algebraMap_eq_smul_one, blockDiagonalOp_basis, TensorProduct.tmul_smul]
  map_star' A := by
    change _ = (blockDiagonalOp A).adjoint
    simp only [blockDiagonalOp, map_add, Operator.adjoint_tensor, Operator.adjoint_outer]
    rfl

/-- Setting the zero block to one gives the usual coherent control operator. -/
lemma blockDiagonalHom_one_left (A : Operator H) :
    blockDiagonalHom H (1, A) = controlledOp A := rfl

/-- Coherent control preserves the identity and ordered products of target operators. -/
def controlledOpHom (H : Qudit) : Operator H →* Operator (Qubit ⊗ H) :=
  (blockDiagonalHom H).toMonoidHom.comp ((1 : Operator H →* Operator H).prod (.id _))

/-- The multiplicative control map acts by the existing controlled operator. -/
lemma controlledOpHom_apply (A : Operator H) : controlledOpHom H A = controlledOp A := rfl

/-- Equal blocks give an unconditional operation on the target register. -/
lemma blockDiagonalHom_diag (A : Operator H) :
    blockDiagonalHom H (A, A) = Operator.oneTensorHom Qubit H A := by
  apply control_operator_ext
  intro i w
  change blockDiagonalOp (A, A) _ = _
  simp [blockDiagonalOp_basis, Operator.oneTensorHom_apply]

/-- Embed a Hamiltonian in the control-one block, linearly over the real strengths. -/
def controlledHamiltonian (H : Qudit) :
    selfAdjoint (Operator H) →ₗ[ℝ] selfAdjoint (Operator (Qubit ⊗ H)) :=
  let embed := ((blockDiagonalHom H).toAlgHom.toLinearMap.restrictScalars ℝ) ∘ₗ
    (LinearMap.inr ℝ (Operator H) (Operator H)) ∘ₗ (selfAdjoint.submodule ℝ (Operator H)).subtype
  embed.codRestrict (selfAdjoint.submodule ℝ (Operator (Qubit ⊗ H))) fun K =>
    (show IsSelfAdjoint ((0, K.val) : Operator H × Operator H) from
      Prod.ext (star_zero _) K.prop.star_eq).map (blockDiagonalHom H)

/-- The lifted Hamiltonian is the tensor product of the one-bit projector and the target. -/
lemma controlledHamiltonian_val (K : selfAdjoint (Operator H)) :
    (controlledHamiltonian H K).val =
      Operator.tensor (Operator.outer (ZBasis 2 1) (ZBasis 2 1)) K.val := by
  change Operator.tensor _ 0 + _ = _
  simp only [Operator.tensor, TensorProduct.map_zero_right, zero_add]
  rfl

/-- Supporting a Hamiltonian on the control-one subspace does not increase its norm. -/
lemma norm_controlledHamiltonian_le (K : selfAdjoint (Operator H)) :
    ‖(controlledHamiltonian H K).val‖ ≤ ‖K.val‖ := by
  let P := Operator.outer (ZBasis 2 1) (ZBasis 2 1)
  let f := LinearMap.toContinuousLinearMap P
  let g := LinearMap.toContinuousLinearMap K.val
  have he : TensorProduct.mapL f g =
      LinearMap.toContinuousLinearMap (Operator.tensor P K.val) := by
    ext x : 1
    exact TensorProduct.mapL_apply _ _ _
  have hb := TensorProduct.norm_mapL_le f g
  dsimp only [f, g] at he hb
  rw [he, Operator.norm_toContinuousLinearMap, Operator.norm_toContinuousLinearMap,
    Operator.norm_toContinuousLinearMap] at hb
  have hp : ‖P‖ = 1 := by
    change ‖InnerProductSpace.rankOne ℂ (ZBasis 2 1) (ZBasis 2 1)‖ = 1
    simp [InnerProductSpace.norm_rankOne]
  simpa only [controlledHamiltonian_val, hp, one_mul] using hb

/-- The rotation of the lifted term is coherent control of its full target rotation. -/
lemma hamiltonianRotation_controlledHamiltonian (K : selfAdjoint (Operator H)) (s : ℝ) :
    (hamiltonianRotation (controlledHamiltonian H K) s).val =
      controlledOp (hamiltonianRotation K s).val := by
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Operator (Qubit ⊗ H)) := .restrictScalars ℚ ℂ _
  let D := blockDiagonalHom H
  have h : s • hamiltonianGenerator (controlledHamiltonian H K) =
      D ((0, s • hamiltonianGenerator K) : Operator H × Operator H) := by
    change s • ((-Complex.I) • D (0, K.val)) = _
    rw [← Complex.coe_smul, ← map_smul, ← map_smul]
    apply congrArg D
    simp [hamiltonianGenerator, Complex.coe_smul]
  rw [hamiltonianRotation_val, h,
    ← map_exp D D.toAlgHom.toLinearMap.continuous_of_finiteDimensional]
  change D _ = D (1, (hamiltonianRotation K s).val)
  apply congrArg D
  apply Prod.ext
  · rw [Prod.fst_exp]; exact exp_zero
  · rw [Prod.snd_exp, hamiltonianRotation_val]

end

end Qudit.Qubit
