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

private theorem term_evolution (P : selfAdjoint (Operator (tensorCopies Qubit 2))) (c δ : ℝ) :
    (hamiltonianGate (c • P) δ).toOperator =
      exp (((-Complex.I) * (δ : ℂ) * (c : ℂ)) • P.val) := by
  change exp (δ • ((-Complex.I) • (c • P.val))) = _
  simp only [← Complex.coe_smul, smul_smul]
  rw [mul_left_comm, mul_assoc]

/-- Computing parity, rotating its target, and uncomputing implements the ZZ exponential. -/
theorem controlledNot_rz_controlledNot (c δ : ℝ) :
    Qubit.CNOT.hom * Operator.oneTensorHom Qubit Qubit (endAlgEquiv Qubit (rz (2 * c * δ))) *
        Qubit.CNOT.hom =
      exp (((-Complex.I) * (δ : ℂ) * (c : ℂ)) • zz.val) :=
  cnot_rz_cnot_eq_exp_pauliZZ c δ

private theorem map_pair_exp (A : Operator (Qubit ⊗ Qubit)) :
    firstPairOp Qubit 0 (exp A) = exp (firstPairOp Qubit 0 A) := by
  let : NormedAlgebra ℚ (Operator (Qubit ⊗ Qubit)) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Operator (tensorCopies Qubit 2)) := .restrictScalars ℚ ℂ _
  let F : Operator (Qubit ⊗ Qubit) →⋆ₐ[ℂ] Operator (tensorCopies Qubit 2) := firstPairOp Qubit 0
  change F (exp A) = exp (F A)
  exact map_exp F F.toAlgHom.toLinearMap.continuous_of_finiteDimensional A

/-- The five native gates implement one ordered Trotter step exactly. -/
theorem toOperator_step (a b J δ : ℝ) :
    (step a b J δ).toOperator = (trotterStep (terms a b J) δ).toOperator := by
  have hleft := liftHamiltonianGate_eq_exp (siteOp Qubit 1 0) pauliXHamiltonian a δ
  have hright := liftHamiltonianGate_eq_exp (siteOp Qubit 1 1) pauliXHamiltonian b δ
  have hzz := congrArg (firstPairOp Qubit 0) (controlledNot_rz_controlledNot J δ)
  simp only [map_mul, map_pair_exp, map_smul, firstPairOp_right] at hzz
  change (firstPairOp Qubit 0 Qubit.CNOT.hom) *
      siteOp Qubit 1 1 (endAlgEquiv Qubit (rz (2 * J * δ))) *
      (firstPairOp Qubit 0 Qubit.CNOT.hom) = _ at hzz
  change siteOp Qubit 1 0 (endAlgEquiv Qubit (rx (2 * a * δ))) = _ at hleft
  change siteOp Qubit 1 1 (endAlgEquiv Qubit (rx (2 * b * δ))) = _ at hright
  let gates : List (IsingChain.Gate 1) :=
    [.rx 0 (2 * a * δ), .rx 1 (2 * b * δ), .cnot 0, .rz 1 (2 * J * δ), .cnot 0]
  have hstep : step a b J δ = IsingChain.program gates := rfl
  have hnative := UnitaryProgram.toOperator_sequence (gates.map IsingChain.Gate.program)
  change (IsingChain.program gates).toOperator = _ at hnative
  rw [hstep, hnative]
  have hlist : List.finRange 3 = [0, 1, 2] := by decide
  simp only [gates, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, UnitaryProgram.toOperator_sequence,
    List.reverse_cons, List.reverse_nil, IsingChain.Gate.toOperator_rx,
    IsingChain.Gate.toOperator_rz, IsingChain.Gate.toOperator_cnot, trotterStep, hlist,
    List.prod_cons, List.prod_nil, mul_one]
  change (firstPairOp Qubit 0 Qubit.CNOT.hom) *
      (siteOp Qubit 1 1 (endAlgEquiv Qubit (rz (2 * J * δ))) *
        (firstPairOp Qubit 0 Qubit.CNOT.hom * _)) = _
  rw [← mul_assoc, ← mul_assoc, hzz, hright, hleft]
  simp only [terms, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [term_evolution zzRegister J δ, term_evolution xRight b δ, term_evolution xLeft a δ]
  rfl

/-- Repeat the physical slice at time `t/n` for `n` steps. -/
def circuit (a b J t : ℝ) (n : ℕ) : UnitaryProgram (tensorCopies Qubit 2) :=
  IsingChain.program (IsingChain.circuit ![a, b] ![J] t n)

/-- The repeated circuit has the same operator as the generic product formula. -/
theorem toOperator_circuit (a b J t : ℝ) (n : ℕ) :
    (circuit a b J t n).toOperator =
      (trotterProgram (S := tensorCopies Qubit 2) (terms a b J) t n).toOperator := by
  let δ := t / n
  have hs := toOperator_step a b J δ
  refine (IsingChain.toOperator_replicate n _).trans
    ((congrArg (fun U : Operator (tensorCopies Qubit 2) => U ^ n) hs).trans ?_)
  simp [trotterProgram, UnitaryProgram.toOperator_sequence, δ]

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
