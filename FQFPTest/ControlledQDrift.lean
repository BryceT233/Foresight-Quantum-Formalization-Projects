/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.ControlledQDrift
import FQFP.QuantumProgram.IsingChain.Instruction

/-!
# Regression tests for coherently controlled qDRIFT
-/

open CategoryTheory MonoidalCategory Qudit Qudit.Qubit QuantumProgram
open scoped TensorProduct

noncomputable section

private def flipX : unitary (Operator Qubit) :=
  let e : End Qubit ≃⋆ₐ[ℂ] Operator Qubit :=
    .ofAlgEquiv (endAlgEquiv Qubit) endAlgEquiv_star
  ⟨e pauliX, Unitary.map_mem e ((End.mem_unitary_iff pauliX).mpr inferInstance)⟩

private lemma star_pauliX_op : star (endAlgEquiv Qubit pauliX) = endAlgEquiv Qubit pauliX :=
  (isSelfAdjoint_hom isSelfAdjoint_pauliX).star_eq

private lemma flipX_negates_Z :
    star flipX.val * pauliZHamiltonian.val * flipX.val = -pauliZHamiltonian.val := by
  change star (endAlgEquiv Qubit pauliX) * endAlgEquiv Qubit pauliZ * endAlgEquiv Qubit pauliX = _
  rw [star_pauliX_op, ← map_mul, ← map_mul, mul_assoc,
    pauliZ_mul_pauliX, mul_neg, ← mul_assoc, pauliX_mul_self, one_mul, map_neg]
  rfl

-- The two controlled auxiliaries of the Z example are both CNOT.
example :
    (ControlledRotationGate.program (.auxiliary flipX)).toOperator = CNOT.hom ∧
      (ControlledRotationGate.program (.auxiliary (star flipX))).toOperator = CNOT.hom := by
  rw [CNOT_eq_controlled_pauliX]
  refine ⟨rfl, ?_⟩
  change controlledOp (star (endAlgEquiv Qubit pauliX)) = _
  rw [star_pauliX_op]
  rfl

-- Either basis bit and arbitrary independent target amplitudes in superposition.
example (s : ℝ) (u v : Qubit.state) :
    StraightLine.denote ControlledRotationGate.program
      (ControlledRotationGate.halfAngle pauliZHamiltonian flipX s)
      (ZBasis 2 0 ⊗ₜ[ℂ] u + ZBasis 2 1 ⊗ₜ[ℂ] v) =
        ZBasis 2 0 ⊗ₜ[ℂ] u + ZBasis 2 1 ⊗ₜ[ℂ] (hamiltonianRotation pauliZHamiltonian s).val v := by
  rw [ControlledRotationGate.denote_halfAngle _ _ flipX_negates_Z, map_add]
  simp [controlledOp_basis]

variable {H : Qudit} {ι : Type*} [Fintype ι]
variable (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (Q : ι → unitary (Operator H))

-- A three-draw circuit at negative time has six rotations and six auxiliaries on every path.
example (ω : Fin 3 → ι) (hQ : ∀ i, star (Q i).val * (K i).val * (Q i).val = -(K i).val) :
    let gs := qDriftHalfAngleGates K h Q (-1) ω
    gs.countP ControlledRotationGate.isRotation = 6 ∧ gs.countP (fun g => !g.isRotation) = 6 ∧
      StraightLine.denote ControlledRotationGate.program gs =
        controlledOp (qDriftPathUnitary K h (-1) ω).val := by
  obtain ⟨hr, ha⟩ := qDriftHalfAngleGates_counts K h Q (-1) ω
  exact ⟨hr, ha, (denote_qDriftHalfAngleGates K h Q hQ (-1) ω).trans
    ((toOperator_sequence_qDriftGates _ _ _ _).trans (qDriftPathUnitary_controlled K h (-1) ω))⟩

-- The zero-time compiler emits the empty list, including when there are no labels.
example (ε : ℝ) (ω : Fin (qDriftSteps (∑ i, h i) 0 ε) → ι) :
    qDriftHalfAngleGates K h Q 0 ω = [] := by
  have hn := qDriftSteps_eq_zero (mul_zero (∑ i, h i)) ε
  have hnil : List.ofFn ω = [] := List.length_eq_zero_iff.mp (List.length_ofFn.trans hn)
  simp [qDriftHalfAngleGates, hnil]

#print axioms Qudit.Qubit.hamiltonianRotation_controlledHamiltonian
#print axioms QuantumProgram.controlledQDrift_precision_and_cost
#print axioms QuantumProgram.ControlledRotationGate.denote_halfAngle
#print axioms QuantumProgram.half_diamondNorm_qDriftHalfAngleGates_sub_le
