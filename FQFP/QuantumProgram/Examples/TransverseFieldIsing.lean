/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Qhl source for the transverse-field Ising slice and its ordered product specification.
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Register/TFIM.lean
Qhl/Examples/TrotterTFIMTriple.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.IsingChain.Instruction
import FQFP.QuantumProgram.IsingChain.Evolution

/-!
# Two-qubit transverse-field Ising simulation

For the signed Hamiltonian `a X⊗I + b I⊗X + J Z⊗Z`, one slice executes two local
X rotations followed by a parity computation, a local Z rotation and parity uncomputation.
The two-site native circuit and its Hoare command use the same instructions. Their
specification uses the ordered Trotter product with the half-angle convention for rotations.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit NormedSpace

namespace QuantumProgram

noncomputable section

/-- A Hermitian two-by-two matrix induces a self-adjoint qubit operator. -/
theorem isSelfAdjoint_of_hermitian_qubit_matrix (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.conjTranspose = M) :
    _root_.IsSelfAdjoint (matrixToEnd M).asHom.hom :=
  isSelfAdjoint_hom ((isSelfAdjoint_matrixToEnd_iff M).2 hM)

namespace TransverseFieldIsing

/-- Transverse field on the left qubit. -/
def xLeft : selfAdjoint (Operator (tensorCopies Qubit 2)) :=
  ⟨_, pauliXHamiltonian.prop.map (siteOp Qubit 1 0)⟩

/-- Transverse field on the right qubit. -/
def xRight : selfAdjoint (Operator (tensorCopies Qubit 2)) :=
  ⟨_, pauliXHamiltonian.prop.map (siteOp Qubit 1 1)⟩

/-- The two-qubit example uses the common Pauli ZZ Hamiltonian. -/
abbrev zz : selfAdjoint (Operator (Qubit ⊗ Qubit)) := pauliZZHamiltonian

/-- The two-body interaction on the two-site register. -/
def zzRegister : selfAdjoint (Operator (tensorCopies Qubit 2)) :=
  ⟨_, zz.prop.map (firstPairOp Qubit 0)⟩

/-- The three terms in gate execution order, with independent real field strengths. -/
def terms (a b J : ℝ) : Fin 3 → selfAdjoint (Operator (tensorCopies Qubit 2)) :=
  ![a • xLeft, b • xRight, J • zzRegister]

/-- One physical slice, with the left qubit controlling both CNOT gates. -/
def step (a b J δ : ℝ) : UnitaryProgram (tensorCopies Qubit 2) :=
  IsingChain.program (IsingChain.slice ![a, b] ![J] δ)

/-- Computing parity, rotating its target, and uncomputing implements the ZZ exponential. -/
theorem controlledNot_rz_controlledNot (c δ : ℝ) :
    Qubit.CNOT.hom * Operator.oneTensorHom Qubit Qubit (endAlgEquiv Qubit (rz (2 * c * δ))) *
        Qubit.CNOT.hom =
      exp (((-Complex.I) * (δ : ℂ) * (c : ℂ)) • zz.val) :=
  cnot_rz_cnot_eq_exp_pauliZZ c δ

/-- The five native gates implement one ordered Trotter step exactly. -/
theorem toOperator_step (a b J δ : ℝ) :
    (step a b J δ).toOperator = (trotterStep (terms a b J) δ).toOperator := by
  let : NormedAlgebra ℚ (Operator (tensorCopies Qubit 2)) := .restrictScalars ℚ ℂ _
  have hzz : IsingChain.edgeZZ (0 : Fin 1) = zzRegister.val :=
    (firstPairOp_tensor Qubit 0 pauliZHamiltonian.val pauliZHamiltonian.val).symm
  -- Later gates multiply on the left, so the right field appears first in the product.
  have hx : Commute xRight.val xLeft.val :=
    commute_siteOp 1 (show (1 : Fin 2) ≠ 0 by decide) pauliXHamiltonian.val pauliXHamiltonian.val
  rw [step, IsingChain.toOperator_slice, IsingChain.interactionHamiltonian, Fin.sum_univ_one,
    hzz, IsingChain.fieldHamiltonian, Fin.sum_univ_two, smul_add, add_comm (_ • _),
    exp_add_of_commute]
  · rw [trotterStep, UnitaryProgram.toOperator_sequence_map,
      show (List.finRange 3).reverse = [2, 1, 0] by decide]
    simp [terms, toOperator_hamiltonianGate, hamiltonianRotation_val, hamiltonianGenerator,
      mul_smul, smul_comm Complex.I, IsingChain.siteX, xLeft, xRight, pauliXHamiltonian]
  · simp only [smul_smul]
    exact (hx.smul_left _).smul_right _

/-- Repeat the physical slice at time `t/n` for `n` steps. -/
def circuit (a b J t : ℝ) (n : ℕ) : UnitaryProgram (tensorCopies Qubit 2) :=
  IsingChain.program (IsingChain.circuit ![a, b] ![J] t n)

/-- The repeated circuit has the same operator as the generic product formula. -/
theorem toOperator_circuit (a b J t : ℝ) (n : ℕ) :
    (circuit a b J t n).toOperator =
      (trotterProgram (S := tensorCopies Qubit 2) (terms a b J) t n).toOperator := by
  refine (IsingChain.toOperator_replicate n _).trans ?_
  simpa [step, trotterProgram, UnitaryProgram.toOperator_sequence] using
    congrArg (· ^ n) (toOperator_step a b J (t / n))

/-- Execute the two-site circuit as a sequence of native Hoare commands. -/
def circuitCommand {Store : Type*} (a b J t : ℝ) (n : ℕ) :
    Command Store (Fin 2) (tensorCopies Qubit 2) :=
  IsingChain.command (IsingChain.circuit ![a, b] ![J] t n)

/-- For any postcondition, the Trotter channel gives the precondition of the native commands. -/
theorem derivTot_circuit {Store : Type*} (a b J t : ℝ) (n : ℕ)
    (A : Assertion Store (tensorCopies Qubit 2)) :
    DerivTot (A.channelPre fun _ => (trotterProgram (terms a b J) t n).toChannel)
      (circuitCommand a b J t n) A := by
  have he : (circuit a b J t n).toChannel = (trotterProgram (terms a b J) t n).toChannel :=
    QuantumChannel.ext (congrArg (Superoperator.conjugate
      (H := tensorCopies Qubit 2) (K := tensorCopies Qubit 2))
      (toOperator_circuit a b J t n))
  rw [← he]
  exact IsingChain.derivTot_command (e := 1) _ A

/-- Compile the transverse-field Ising evolution to a circuit at the requested tolerance. -/
def simulation (a b J t ε : ℝ) : UnitaryProgram (tensorCopies Qubit 2) :=
  circuit a b J t (trotterSteps (S := tensorCopies Qubit 2) (terms a b J) t ε)

/-- The compiled circuit approximates the full Ising exponential in operator norm. -/
theorem simulation_error_le (a b J t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(simulation a b J t ε).toOperator -
      exp (((-Complex.I) * (t : ℂ)) • (a • xLeft.val + b • xRight.val + J • zzRegister.val))‖ ≤
      ε := by
  rw [simulation, toOperator_circuit]
  have hsum : ∑ i, (terms a b J i).val =
      a • xLeft.val + b • xRight.val + J • zzRegister.val := by
    rw [Fin.sum_univ_three]
    rfl
  simpa only [trotterSimulation, hsum] using
    trotterSimulation_error_le (S := tensorCopies Qubit 2) (terms a b J) t hε

end TransverseFieldIsing

end

end QuantumProgram
