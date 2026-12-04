/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.ControlledHamiltonian
public import FQFP.QuantumProgram.Circuit.Trotter

/-!
# Half-angle decomposition of a controlled Hamiltonian rotation

A unitary that conjugates the target Hamiltonian to its negative turns two unconditional
half-angle rotations and two controlled auxiliary gates into one coherent controlled rotation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit Qudit.Qubit NormedSpace

namespace QuantumProgram

noncomputable section

variable {H : Qudit}

/-- Native instructions in a half-angle synthesis on a control qubit and its target. -/
inductive ControlledRotationGate (H : Qudit) where
  /-- Apply a signed Hamiltonian rotation on the target alone. -/
  | rotation (K : selfAdjoint (Operator H)) (s : ℝ)
  /-- Apply the given target unitary under coherent control. -/
  | auxiliary (Q : unitary (Operator H))

namespace ControlledRotationGate

/-- Interpret the two instruction kinds on the joint memory. -/
def program : ControlledRotationGate H → UnitaryProgram (Qubit ⊗ H)
  | .rotation K s => UnitaryProgram.liftGate (Operator.oneTensorHom Qubit H)
      (hamiltonianGate K s).denoteEnd
  | .auxiliary Q => .gateHom .whole (controlled (unitaryHom Q))

/-- Select target rotations for resource counts. -/
def isRotation : ControlledRotationGate H → Bool
  | .rotation .. => true
  | .auxiliary .. => false

/-- The chronological instruction list for one signed full angle. -/
def halfAngle (K : selfAdjoint (Operator H)) (Q : unitary (Operator H)) (s : ℝ) :
    List (ControlledRotationGate H) :=
  [.rotation K (s / 2), .auxiliary Q, .rotation K (-(s / 2)), .auxiliary (star Q)]

private lemma rotation_block (K : selfAdjoint (Operator H)) (s : ℝ) :
    (program (.rotation K s)).toOperator =
      blockDiagonalHom H ((hamiltonianRotation K s).val, (hamiltonianRotation K s).val) := by
  rw [blockDiagonalHom_diag]
  exact congrArg (Operator.oneTensorHom Qubit H) (toOperator_hamiltonianGate K s)

private lemma auxiliary_block (Q : unitary (Operator H)) :
    (program (.auxiliary Q)).toOperator = blockDiagonalHom H (1, Q.val) := rfl

private lemma conjugate_rotation_neg (K : selfAdjoint (Operator H)) (Q : unitary (Operator H))
    (hQ : star Q.val * K.val * Q.val = -K.val) (s : ℝ) :
    star Q.val * (hamiltonianRotation K (-s)).val * Q.val = (hamiltonianRotation K s).val := by
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℂ _
  have h : SemiconjBy (star Q.val) K.val (-K.val) := by
    rw [SemiconjBy, ← hQ, mul_assoc (star Q.val * K.val), Unitary.mul_star_self_of_mem Q.prop,
      mul_one]
  have hg : SemiconjBy (star Q.val) ((-s) • hamiltonianGenerator K)
      (s • hamiltonianGenerator K) := by
    simpa only [hamiltonianGenerator, smul_neg, neg_smul, neg_neg] using
      (h.smul_right (-Complex.I)).smul_right (-s)
  rw [hamiltonianRotation_val, hamiltonianRotation_val, hg.exp_right.eq, mul_assoc,
    Unitary.star_mul_self_of_mem Q.prop, mul_one]

/-- Exact operator synthesis, preserving the relative phase of the two control branches. -/
theorem denote_halfAngle (K : selfAdjoint (Operator H)) (Q : unitary (Operator H))
    (hQ : star Q.val * K.val * Q.val = -K.val) (s : ℝ) :
    StraightLine.denote program (halfAngle K Q s) = controlledOp (hamiltonianRotation K s).val := by
  let : NormedAlgebra ℚ (Operator H) := .restrictScalars ℚ ℂ _
  simp only [halfAngle, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    rotation_block, auxiliary_block, ← map_mul, ← blockDiagonalHom_one_left]
  apply congrArg (blockDiagonalHom H)
  apply Prod.ext
  · change 1 * (hamiltonianRotation K (-(s / 2))).val * 1 * (hamiltonianRotation K (s / 2)).val = 1
    rw [one_mul, mul_one, hamiltonianRotation_val, hamiltonianRotation_val, neg_smul]
    exact TrotterError.exp_neg_mul_self _
  · change star Q.val * (hamiltonianRotation K (-(s / 2))).val * Q.val *
      (hamiltonianRotation K (s / 2)).val = (hamiltonianRotation K s).val
    rw [conjugate_rotation_neg K Q hQ, ← pow_two]
    exact (congrArg Subtype.val (hamiltonianRotation_eq_pow_of_div K s (n := 2) (by decide))).symm

end ControlledRotationGate

end

end QuantumProgram
