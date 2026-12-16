/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric
public import FQFP.QuantumProgram.Circuit.PauliRotation

/-!
# Exact relations for parameterized circuits

The labels in the docstrings refer to Figure 3 of Clément, Delorme and Perdrix,
*Minimal Equational Theories for Quantum Circuits* (https://arxiv.org/abs/2311.07476).
Lists run from left to right. Both scalar gates and phase shifts retain their exact phase.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Qudit Complex
open scoped TensorProduct

namespace QuantumProgram.Parametric

variable {n : ℕ}

/-- A full turn of global phase is the empty circuit (S₂π), including at width zero. -/
theorem denote_globalPhase_two_pi :
    denote [Instruction.globalPhase (n := n) (2 * Real.pi)] = denote [] := by
  simp [denote, StraightLine.denote_cons, StraightLine.denote_nil, toOperator_globalPhase,
    exp_two_pi_mul_I]

/-- Multiplication of the scalar phase operators adds their angles. -/
theorem globalPhase_mul (a b : ℝ) :
    (Instruction.globalPhase (n := n) b).program.toOperator *
      (Instruction.globalPhase a).program.toOperator =
      (Instruction.globalPhase (a + b)).program.toOperator := by
  simp [toOperator_globalPhase, mul_add, exp_add, smul_smul, mul_comm]

/-- Consecutive scalar phases add their angles (S+). -/
theorem denote_globalPhase_pair (a b : ℝ) :
    denote [Instruction.globalPhase (n := n) a, .globalPhase b] =
      denote [.globalPhase (a + b)] := by
  simpa only [StraightLine.denote_pair, StraightLine.denote_singleton]
    using globalPhase_mul (n := n) a b

/-- The operator of Hadamard on a selected wire squares to the identity. -/
theorem hadamard_mul_self (r : Fin 1 ↪ Fin n) :
    (Instruction.h r).program.toOperator * (Instruction.h r).program.toOperator = 1 :=
  map_mul_eq_one (StraightLine.singleSiteLift (fun _ => Qubit) r) Qubit.H_mul_self

/-- Two Hadamards on the same wire cancel (H²). -/
theorem denote_h_pair (r : Fin 1 ↪ Fin n) : denote [.h r, .h r] = denote [] := by
  simpa only [StraightLine.denote_pair, StraightLine.denote_nil] using hadamard_mul_self r

/-- A zero-angle phase shift is the empty circuit (P₀). -/
theorem denote_phase_zero (r : Fin 1 ↪ Fin n) : denote [.phase 0 r] = denote [] := by
  change StraightLine.singleSiteLift (fun _ => Qubit) r (Qubit.phaseShift 0) = 1
  simp only [Qubit.phaseShift_zero, map_one]

/-- The first wire of an ordered CNOT pair, as a one-wire operand. -/
def controlWire (r : Fin 2 ↪ Fin n) : Fin 1 ↪ Fin n := Fin.castSuccEmb.trans r

/-- The second wire of an ordered CNOT pair, as a one-wire operand. -/
def targetWire (r : Fin 2 ↪ Fin n) : Fin 1 ↪ Fin n := (Fin.succEmb 1).trans r

/-- Embed a two-qubit operator on an ordered pair of wires. -/
abbrev pairLift (r : Fin 2 ↪ Fin n) :
    Operator (Qubit ⊗ Qubit) →⋆ₐ[ℂ] Operator (qubitMemory n) :=
  (orderedLift (fun _ => Qubit) r).comp (firstPairOp Qubit 0)

private theorem singleSiteLift_eq (r : Fin 1 ↪ Fin n) (A : End Qubit) :
    StraightLine.singleSiteLift (fun _ => Qubit) r A =
      (Register.site (fun _ => Qubit) (r 0)).liftOperator A.asHom.hom :=
  orderedLift_site (fun _ => Qubit) r 0 A.asHom.hom

private theorem pairLift_control (r : Fin 2 ↪ Fin n) (A : End Qubit) :
    StraightLine.singleSiteLift (fun _ => Qubit) (controlWire r) A =
      pairLift r (Operator.tensor A.asHom.hom 1) := by
  rw [singleSiteLift_eq]
  exact ((orderedLift_firstPairOp_tensor r A.asHom.hom 1).trans
    (by rw [map_one, mul_one]; rfl)).symm

private theorem pairLift_target (r : Fin 2 ↪ Fin n) (A : End Qubit) :
    StraightLine.singleSiteLift (fun _ => Qubit) (targetWire r) A =
      pairLift r (Operator.tensor 1 A.asHom.hom) := by
  rw [singleSiteLift_eq]
  exact ((orderedLift_firstPairOp_tensor r 1 A.asHom.hom).trans
    (by rw [map_one, one_mul]; rfl)).symm

private theorem pairLift_control_phase (r : Fin 2 ↪ Fin n) (a : PhaseAngle) :
    (Instruction.phaseGate a (controlWire r)).program.toOperator =
      pairLift r (Operator.tensor (Qubit.phaseShift a.value).asHom.hom 1) :=
  pairLift_control r _

private theorem pairLift_target_phase (r : Fin 2 ↪ Fin n) (a : PhaseAngle) :
    (Instruction.phaseGate a (targetWire r)).program.toOperator =
      pairLift r (Operator.tensor 1 (Qubit.phaseShift a.value).asHom.hom) :=
  pairLift_target r _

private theorem pairLift_target_h (r : Fin 2 ↪ Fin n) :
    (Instruction.h (targetWire r)).program.toOperator =
      pairLift r (Operator.tensor 1 Qubit.H.asHom.hom) :=
  pairLift_target r _

/-- A CNOT instruction acts by the ordered lift of the two-qubit CNOT operator. -/
theorem pairLift_cnot (r : Fin 2 ↪ Fin n) :
    (Instruction.cnot r).program.toOperator = pairLift r Qubit.CNOT.hom := rfl

/-- Conjugating any phase on the control by CNOT preserves it (C). -/
theorem denote_cnot_control_phase_cnot (r : Fin 2 ↪ Fin n) (a : ℝ) :
    denote [.cnot r, .phase a (controlWire r), .cnot r] = denote [.phase a (controlWire r)] := by
  simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    Instruction.phase, pairLift_control_phase, PhaseAngle.value, pairLift_cnot]
  rw [← map_mul, ← map_mul]
  apply congrArg (pairLift r)
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply,
    mul_apply_eq_comp]
  rw [Qubit.CNOT_basis i j, Operator.tensor_apply, Operator.tensor_apply]
  change Qubit.CNOT.hom (((Qubit.phaseShift a).asHom (ZBasis 2 i)) ⊗ₜ[ℂ] ZBasis 2 (i + j)) =
    ((Qubit.phaseShift a).asHom (ZBasis 2 i)) ⊗ₜ[ℂ] ZBasis 2 j
  rw [Qubit.phaseShift_basis, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    map_smul, Qubit.CNOT_basis]
  fin_cases i <;> fin_cases j <;> rfl

/-- The placed CNOT operator squares to the identity on the whole memory. -/
theorem cnot_mul_self (r : Fin 2 ↪ Fin n) :
    (Instruction.cnot r).program.toOperator * (Instruction.cnot r).program.toOperator = 1 :=
  map_mul_eq_one (pairLift r) Qubit.CNOT_mul_self

/-- Two adjacent CNOTs on the same ordered pair cancel. -/
theorem denote_cnot_pair (r : Fin 2 ↪ Fin n) : denote [.cnot r, .cnot r] = denote [] := by
  simpa only [StraightLine.denote_pair, StraightLine.denote_nil] using cnot_mul_self r

/-- A CNOT commutes with every phase shift on its control, by relation (C). -/
theorem commute_cnot_control_phase (r : Fin 2 ↪ Fin n) (a : ℝ) :
    Commute (Instruction.cnot r).program.toOperator
      (Instruction.phase a (controlWire r)).program.toOperator := by
  have h := congrArg (· * (Instruction.cnot r).program.toOperator)
    (denote_cnot_control_phase_cnot r a)
  simpa only [StraightLine.denote_cons, StraightLine.denote_nil, one_mul, Commute, SemiconjBy,
    mul_assoc, cnot_mul_self, mul_one] using h

private theorem hadamard_cnot_hadamard_basis (i j : Fin 2) :
    let H := Operator.tensor (1 : Operator Qubit) Qubit.H.asHom.hom
    (H * Qubit.CNOT.hom * H) (ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 j) =
      (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1) • (ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 j) := by
  have hh (v : Qubit.state) : Qubit.H.asHom (Qubit.H.asHom v) = v :=
    congrArg (fun U : End Qubit => U.asHom v) Qubit.H_mul_self
  have hx (v : Qubit.state) : Qubit.H.asHom (Qubit.pauliX.asHom (Qubit.H.asHom v)) =
      (Qubit.phaseShift Real.pi).asHom v := by
    have e : Qubit.H * Qubit.pauliX * Qubit.H = Qubit.phaseShift Real.pi := by
      rw [Qubit.H_mul_pauliX, mul_assoc, Qubit.H_mul_self, mul_one, Qubit.phaseShift_pi]
    exact congrArg (fun U : End Qubit => U.asHom v) e
  dsimp only
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Operator.tensor_apply, one_apply_eq_self,
    Qubit.CNOT_eq_controlled_pauliX]
  change Operator.tensor 1 Qubit.H.asHom.hom
    (Qubit.controlled Qubit.pauliX.asHom (ZBasis 2 i ⊗ₜ[ℂ] Qubit.H.asHom (ZBasis 2 j))) = _
  rw [Qubit.controlled_basis, Operator.tensor_apply, one_apply_eq_self]
  fin_cases i <;> fin_cases j <;> simp [hh, hx, Qubit.phaseShift_basis, TensorProduct.tmul_neg]

private theorem phase_control_basis (a : ℝ) (i j : Fin 2) :
    Operator.tensor (Qubit.phaseShift a).asHom.hom (1 : Operator Qubit)
      (ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 j) =
      (if i = 0 then 1 else exp (a * I)) • (ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 j) := by
  rw [Operator.tensor_apply, one_apply_eq_self, TensorProduct.smul_tmul', ← Qubit.phaseShift_basis]

private theorem phase_target_basis (a : ℝ) (i j : Fin 2) :
    Operator.tensor (1 : Operator Qubit) (Qubit.phaseShift a).asHom.hom
      (ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 j) =
      (if j = 0 then 1 else exp (a * I)) • (ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 j) := by
  rw [Operator.tensor_apply, one_apply_eq_self, ← TensorProduct.tmul_smul, ← Qubit.phaseShift_basis]

/-- Conjugating Z on the target by CNOT gives Z on each operand. -/
theorem denote_cnot_target_z_cnot (r : Fin 2 ↪ Fin n) (a : PhaseAngle)
    (ha : Qubit.phaseShift a.value = Qubit.pauliZ) :
    denote [.cnot r, .phaseGate a (targetWire r), .cnot r] =
      denote [.phaseGate a (controlWire r), .phaseGate a (targetWire r)] := by
  simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    pairLift_cnot, pairLift_target_phase, pairLift_control_phase, ha, ← Qubit.phaseShift_pi,
    ← map_mul (pairLift r)]
  apply congrArg (pairLift r)
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply, mul_apply_eq_comp]
  rw [Qubit.CNOT_basis i j, phase_target_basis _ i (i + j), phase_control_basis _ i j]
  simp only [map_smul]
  rw [Qubit.CNOT_basis i (i + j), phase_target_basis _ i j]
  fin_cases i <;> fin_cases j <;> norm_num [smul_smul]

/-- The Hadamard and the phase-polynomial implementations of controlled Z coincide (CZ). -/
theorem denote_controlled_z_decompositions (r : Fin 2 ↪ Fin n) :
    denote [.h (targetWire r), .cnot r, .h (targetWire r)] =
      denote [.phaseGate .halfPi (controlWire r), .phaseGate .halfPi (targetWire r),
        .cnot r, .phaseGate .negHalfPi (targetWire r), .cnot r] := by
  simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    pairLift_cnot, pairLift_target_h, pairLift_control_phase,
    pairLift_target_phase, PhaseAngle.value, ← map_mul (pairLift r)]
  apply congrArg (pairLift r)
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply]
  rw [hadamard_cnot_hadamard_basis i j]
  simp only [mul_apply_eq_comp]
  rw [phase_control_basis]
  simp only [map_smul]
  rw [phase_target_basis _ i j]
  simp only [map_smul]
  rw [Qubit.CNOT_basis i j, phase_target_basis _ i (i + j)]
  simp only [map_smul]
  rw [Qubit.CNOT_basis i (i + j)]
  fin_cases i <;> fin_cases j <;> norm_num [exp_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I,
    smul_smul, I_mul_I]

/-- Z-axis rotation on the selected wire, including the scalar phase `exp(-i a/2)`. -/
def rotationZ (r : Fin 1 ↪ Fin n) (a : ℝ) : List (Instruction n) :=
  [.globalPhase (-(a / 2)), .phase a r]

/-- The circuit realizes the Hamiltonian Z rotation on its ordered operand exactly. -/
theorem denote_rotationZ (r : Fin 1 ↪ Fin n) (a : ℝ) :
    denote (rotationZ r a) = StraightLine.singleSiteLift (fun _ => Qubit) r (rz a) := by
  simp only [rotationZ, denote, StraightLine.denote_pair, toOperator_globalPhase,
    mul_smul_comm, mul_one]
  change _ • StraightLine.singleSiteLift (fun _ => Qubit) r (Qubit.phaseShift a) = _
  rw [singleSiteLift_eq, singleSiteLift_eq, rz_eq_smul_phaseShift, map_smul]

/-- X-axis rotation as the list in Figure 2 (1), including its scalar phase. -/
def rotationX (r : Fin 1 ↪ Fin n) (a : ℝ) : List (Instruction n) :=
  [.globalPhase (-a / 2), .h r, .phase a r, .h r]

private theorem phase_h_phase_h_phase :
    Qubit.S * Qubit.H * Qubit.S * Qubit.H * Qubit.S =
      exp (((Real.pi / 4 : ℝ) : ℂ) * I) • Qubit.H := by
  apply (endToMatrix 2).injective
  rw [map_smul]
  simp only [map_mul, Qubit.endToMatrix_S, Qubit.H, endToMatrix_matrixToEnd,
    Qubit.exp_pi_div_four_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
    ring_nf <;> simp [I_sq] <;> ring

/-- The phase-exact Euler decomposition of Hadamard (E_H). -/
theorem denote_h_eq_phase_rotationX_phase (r : Fin 1 ↪ Fin n) :
    denote [.h r] =
      denote ([.phaseGate .halfPi r] ++ rotationX r (Real.pi / 2) ++
        [.phaseGate .halfPi r]) := by
  let F : End Qubit →ₐ[ℂ] Operator (qubitMemory n) :=
    ((orderedLift (fun _ => Qubit) r).toAlgHom.comp
      (Register.left Register.whole).liftOperator.toAlgHom).comp (endAlgEquiv Qubit).toAlgHom
  simp only [rotationX, List.cons_append, List.nil_append, denote, StraightLine.denote_cons,
    StraightLine.denote_nil, one_mul, toOperator_globalPhase]
  change F Qubit.H = F Qubit.S * F Qubit.H * F Qubit.S * F Qubit.H *
    (exp _ • 1) * F Qubit.S
  rw [mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    phase_h_phase_h_phase, map_smul, smul_smul, ← exp_add]
  push_cast
  rw [← add_mul, show -((Real.pi : ℂ) / 2) / 2 + Real.pi / 4 = 0 by ring]
  simp

/-- Reverse the control and target order of an operand pair. -/
def reverseWires (r : Fin 2 ↪ Fin n) : Fin 2 ↪ Fin n :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans r

/-- Reversing the ordered operands twice restores their original order. -/
theorem reverseWires_reverseWires (r : Fin 2 ↪ Fin n) : reverseWires (reverseWires r) = r := by
  ext i
  simp [reverseWires]

private abbrev swapOp : Operator (Qubit ⊗ Qubit) :=
  (TensorProduct.comm ℂ Qubit.state Qubit.state).toLinearMap

/-- Structural wire crossing on the selected pair, interpreted by tensor symmetry. -/
def wireSwapOperator (r : Fin 2 ↪ Fin n) : Operator (qubitMemory n) :=
  orderedLift (fun _ => Qubit) r (firstPairOp Qubit 0
    (TensorProduct.comm ℂ Qubit.state Qubit.state).toLinearMap)

/-- Tensor factors embed separately on the two selected sites. -/
theorem pairLift_tensor (r : Fin 2 ↪ Fin n) (A B : Operator Qubit) :
    pairLift r (Operator.tensor A B) =
      (Register.site (fun _ => Qubit) (r 0)).liftOperator A *
      (Register.site (fun _ => Qubit) (r 1)).liftOperator B :=
  orderedLift_firstPairOp_tensor r A B

private theorem pairLift_reverse (r : Fin 2 ↪ Fin n) (X : Operator (Qubit ⊗ Qubit)) :
    pairLift (reverseWires r) X = pairLift r (swapOp * X * swapOp) := by
  induction X using Operator.tensor_induction_on with
  | htensor A B =>
    have h : swapOp * Operator.tensor A B * swapOp = Operator.tensor B A := by
      apply TensorProduct.ext'
      intro x y
      rfl
    rw [h, pairLift_tensor, pairLift_tensor]
    change (Register.site (fun _ => Qubit) (r 1)).liftOperator A * _ = _
    exact ((Register.disjoint_site (fun _ => Qubit) (i := r 1) (j := r 0)
      (fun e => (by decide : (1 : Fin 2) ≠ 0) (r.injective e))).commute_liftOperator A B).eq
  | hadd A B ha hb => rw [map_add, mul_add, add_mul, map_add, ha, hb]

/-- A forward CNOT followed by a reversed CNOT is a crossing followed by a forward CNOT (B). -/
theorem denote_cnot_reverse_cnot (r : Fin 2 ↪ Fin n) :
    denote [.cnot r, .cnot (reverseWires r)] = denote [.cnot r] * wireSwapOperator r := by
  simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul, pairLift_cnot,
    pairLift_reverse]
  change pairLift r _ * pairLift r _ = pairLift r _ * pairLift r swapOp
  rw [← map_mul, ← map_mul]
  apply congrArg (pairLift r)
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply, mul_apply_eq_comp]
  rw [Qubit.CNOT_basis i j]
  change swapOp (Qubit.CNOT.hom (ZBasis 2 (i + j) ⊗ₜ[ℂ] ZBasis 2 i)) =
    Qubit.CNOT.hom (ZBasis 2 j ⊗ₜ[ℂ] ZBasis 2 i)
  rw [Qubit.CNOT_basis, Qubit.CNOT_basis]
  fin_cases i <;> fin_cases j <;> rfl

/-- A three-CNOT circuit implements structural wire exchange on any ordered pair. -/
theorem denote_three_cnot_eq_wireSwap (r : Fin 2 ↪ Fin n) :
    denote [.cnot r, .cnot (reverseWires r), .cnot r] = wireSwapOperator r := by
  have hb := denote_cnot_reverse_cnot r
  have hc := denote_cnot_pair r
  simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul] at hb hc ⊢
  rw [mul_assoc, hb, ← mul_assoc, hc, one_mul]

/-- Exchange two wires using only instructions of the parameterized gate set. -/
def swapWires (r : Fin 2 ↪ Fin n) : List (Instruction n) :=
  [.cnot r, .cnot (reverseWires r), .cnot r]

/-- List form of (B) for local replacement and compilation, using the verified SWAP circuit. -/
theorem denote_cnot_reverse_eq_swap_cnot (r : Fin 2 ↪ Fin n) :
    denote [.cnot r, .cnot (reverseWires r)] = denote (swapWires r ++ [.cnot r]) := by
  rw [denote_cnot_reverse_cnot]
  simp only [denote, StraightLine.denote_append]
  exact congrArg (_ * ·) (denote_three_cnot_eq_wireSwap r).symm

/-- Reversing the operand order of a crossing does not change its operator. -/
theorem wireSwapOperator_reverse (r : Fin 2 ↪ Fin n) :
    wireSwapOperator (reverseWires r) = wireSwapOperator r := by
  change pairLift (reverseWires r) swapOp = pairLift r swapOp
  rw [pairLift_reverse]
  apply congrArg (pairLift r)
  apply TensorProduct.ext'
  intros
  rfl

/-- Controlled Z is symmetric, including the phase on the doubly occupied basis vector. -/
theorem denote_cz_reverse (r : Fin 2 ↪ Fin n) :
    denote [.h (targetWire r), .cnot r, .h (targetWire r)] =
      denote [.h (controlWire r), .cnot (reverseWires r), .h (controlWire r)] := by
  have ht : controlWire r = targetWire (reverseWires r) := by
    ext i
    fin_cases i
    rfl
  rw [ht]
  simp only [denote, StraightLine.denote_cons, StraightLine.denote_nil, one_mul,
    pairLift_target_h, pairLift_cnot, ← map_mul]
  rw [pairLift_reverse]
  apply congrArg (pairLift r)
  apply ((ZBasis 2).tensorProduct (ZBasis 2)).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply]
  rw [hadamard_cnot_hadamard_basis i j]
  let t := Operator.tensor (1 : Operator Qubit) Qubit.H.asHom.hom
  change _ = swapOp ((t * Qubit.CNOT.hom * t) (ZBasis 2 j ⊗ₜ[ℂ] ZBasis 2 i))
  rw [hadamard_cnot_hadamard_basis j i, map_smul]
  fin_cases i <;> fin_cases j <;> rfl

end QuantumProgram.Parametric
