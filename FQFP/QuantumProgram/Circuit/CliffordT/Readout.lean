/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT
public import FQFP.QuantumProgram.Circuit.CliffordT.Relations

/-!
# Branch operators for native computational-basis readout

The projector is lifted through the same ordered operand used by the native compiler.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.CliffordT.Readout

/-- The physical projector for one outcome of a native single-wire readout. -/
noncomputable def projector {n : ℕ} (r : Fin 1 ↪ Fin n) (i : Fin 2) :
    Operator (qubitMemory n) :=
  (Register.site (fun _ => Qubit) (r 0)).liftOperator (Operator.outer (ZBasis 2 i) (ZBasis 2 i))

private theorem outer_tensor_one (v : Qubit.state) :
    Operator.outer (H := Qubit ⊗ 𝟙_ Qudit) (v ⊗ₜ[ℂ] (1 : ℂ)) (v ⊗ₜ[ℂ] (1 : ℂ)) =
      Operator.tensor (Operator.outer v v) (1 : Operator (𝟙_ Qudit)) := by
  apply TensorProduct.ext'
  intro x z
  change ℂ at z
  rw [Operator.outer_apply (H := Qubit ⊗ 𝟙_ Qudit), Operator.tensor_apply]
  rw [TensorProduct.inner_tmul ℂ v x (1 : ℂ) z]
  simp [Operator.outer_apply, TensorProduct.smul_tmul, mul_comm]
  simpa only [smul_eq_mul, mul_one] using
    (TensorProduct.tmul_smul (z * inner ℂ v x) v (1 : ℂ)).symm

/-- The compiler's lifted readout branch is conjugation by its physical projector. -/
theorem branch_measure {n : ℕ} (r : Fin 1 ↪ Fin n) (i : Fin 2) :
    (orderedInstrument (fun _ => Qubit) r
      (Readout.interpret (.measure r)).instrument).branch i =
        Superoperator.conjugate (projector r i) := by
  let B := (registerBasis (ZBasis 2) 1).reindex (Equiv.funUnique (Fin 1) (Fin 2))
  have hb : B i = ZBasis 2 i ⊗ₜ[ℂ] (1 : ℂ) := by
    rw [OrthonormalBasis.reindex_apply, registerBasis_apply]
    rfl
  have hp : Operator.outer (B i) (B i) =
      Operator.tensor (Operator.outer (ZBasis 2 i) (ZBasis 2 i)) (1 : Operator (𝟙_ Qudit)) := by
    rw [hb]
    exact outer_tensor_one (ZBasis 2 i)
  have hl : (POVM.ofBasis B).luders.branch i =
      Superoperator.conjugate (Operator.outer (B i) (B i)) := by
    apply LinearMap.ext
    intro A
    rw [POVM.luders_ofBasis_branch]
    exact (Superoperator.conjugate_ket_comp_bra_apply (B i) (B i) A).symm
  change orderedSuperoperator (fun _ => Qubit) r ((POVM.ofBasis B).luders.branch i) = _
  rw [hl]
  exact (orderedSuperoperator_conjugate (fun _ => Qubit) r _).trans
    (congrArg Superoperator.conjugate ((congrArg (orderedLift (fun _ => Qubit) r) hp).trans
      ((orderedLift_tensor (fun _ => Qubit) r _ 1).trans
        (by rw [map_one, mul_one]; rfl))))

end QuantumProgram.CliffordT.Readout
