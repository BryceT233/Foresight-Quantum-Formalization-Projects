/-
Copyright (c) 2026 Qedia contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qedia contributors
-/

/-
Single-qubit Hamiltonian rotations from the field and coupling gates in
qedia/quantum-formal-verification @ 3dfe80b893e2ab949a0428a2e18c06153b310bd0
Qhl/Gate/Rx.lean and Qhl/Gate/Rzz.lean

Copyright 2026 Qedia contributors.
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.State.Pure.Qubit
public import FQFP.QuantumProgram.Circuit.Trotter
import FQFP.CQM.Qudit.State.Spectral.EnergyProjection

/-!
# Single-qubit Pauli rotations

The Hamiltonian convention is `exp(-i θ σ / 2)`. Its Z rotation differs from the phase
shift `diag(1, exp(i θ))` by the scalar `exp(-i θ/2)`.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory Qudit

namespace QuantumProgram

/-- Pauli X as a self-adjoint single-qubit Hamiltonian. -/
def pauliXHamiltonian : selfAdjoint (Operator Qubit) :=
  ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliX⟩

/-- Pauli Z as a self-adjoint single-qubit Hamiltonian. -/
def pauliZHamiltonian : selfAdjoint (Operator Qubit) :=
  ⟨_, isSelfAdjoint_hom Qubit.isSelfAdjoint_pauliZ⟩

/-- The rotation `exp(-i θ X/2)` on one qubit. -/
def rx (θ : ℝ) : End Qubit :=
  (hamiltonianGate pauliXHamiltonian (θ / 2)).denoteEnd

instance (θ : ℝ) : IsUnitary (rx θ).asHom := by unfold rx; infer_instance

/-- The rotation `exp(-i θ Z/2)` on one qubit. -/
def rz (θ : ℝ) : End Qubit :=
  (hamiltonianGate pauliZHamiltonian (θ / 2)).denoteEnd

instance (θ : ℝ) : IsUnitary (rz θ).asHom := by unfold rz; infer_instance

/-- The computational basis diagonalizes the Pauli Z Hamiltonian. -/
theorem pauliZHamiltonian_apply_basis (i : Fin 2) :
    pauliZHamiltonian.val (ZBasis 2 i) = if i = 0 then ZBasis 2 i else -ZBasis 2 i := by
  change (matrixToEnd _).asHom (ZBasis 2 i) = _
  rw [matrixToEnd_apply_basis, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- The Hamiltonian Z rotation is a phase shift with its exact scalar correction. -/
theorem rz_eq_smul_phaseShift (θ : ℝ) :
    (rz θ).asHom.hom =
      Complex.exp ((-(θ / 2) : ℝ) * Complex.I) • (Qubit.phaseShift θ).asHom.hom := by
  apply (ZBasis 2).toBasis.ext
  intro i
  let t : ℂ := ((θ / 2 : ℝ) : ℂ)
  have he : NormedSpace.exp ((θ / 2) • schrodingerGenerator pauliZHamiltonian) (ZBasis 2 i) =
      Complex.exp (t * (if i = 0 then -Complex.I else Complex.I)) • ZBasis 2 i := by
    apply Operator.exp_apply_of_eigenvector
    change (θ / 2) • (-Complex.I • pauliZHamiltonian.val (ZBasis 2 i)) = _
    rw [pauliZHamiltonian_apply_basis, ← Complex.coe_smul]
    by_cases h : i = 0 <;> simp [h, t, smul_smul]
  change NormedSpace.exp ((θ / 2) • schrodingerGenerator pauliZHamiltonian) (ZBasis 2 i) = _
  rw [he]
  change _ = Complex.exp ((-(θ / 2) : ℝ) * Complex.I) • (Qubit.phaseShift θ).asHom (ZBasis 2 i)
  rw [Qubit.phaseShift_basis, smul_smul]
  by_cases h : i = 0
  · simp [h, t]
  · simp only [h, ite_false, ← Complex.exp_add]
    congr 2
    dsimp [t]
    push_cast
    ring

end QuantumProgram
