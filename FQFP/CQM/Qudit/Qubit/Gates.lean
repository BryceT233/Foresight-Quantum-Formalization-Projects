/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CQM.Qudit.Basic
import Mathlib.Data.Matrix.Reflection

/-!
# Single-qubit gates

The two-dimensional matrix criteria give the self-adjointness and unitarity
properties of the Pauli and Hadamard gates in the computational basis.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory

namespace Qudit

open ComplexConjugate Complex

/-- A two-by-two Hermitian matrix has real diagonal entries and conjugate off-diagonals. -/
theorem isSelfAdjoint_matrixToEnd_fin_two {a b c d : ℂ} :
    IsSelfAdjoint (matrixToEnd !![a, b; c, d]) ↔
      conj a = a ∧ conj b = c ∧ conj d = d := by
  rw [isSelfAdjoint_matrixToEnd_iff]
  have h : conj c = b ↔ conj b = c := star_eq_iff_star_eq
  simp [Matrix.IsHermitian.ext_iff, Fin.forall_fin_succ, h, and_assoc]

theorem isUnitary_matrixToEnd_of_iff_fin_two {a b c d : ℂ} :
    DaggerCategory.IsUnitary (matrixToEnd !![a, b; c, d]).asHom ↔
      ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ ‖c‖ ^ 2 + ‖d‖ ^ 2 = 1 ∧ conj a * c + conj b * d = 0 := by
  trans ((‖a‖ : ℂ) ^ 2 + ‖b‖ ^ 2 = 1 ∧ a * conj c + b * conj d = 0) ∧
    c * conj a + d * conj b = 0 ∧ (‖c‖ : ℂ) ^ 2 + ‖d‖ ^ 2 = 1
  · rw [isUnitary_matrixToEnd_iff]
    simp [← Matrix.ext_iff, Fin.forall_fin_succ,
      Matrix.vecMul_apply_eq_sum, Complex.mul_conj']
  norm_cast
  refine ⟨fun h ↦ ⟨h.1.1, h.2.2, by rw [← h.2.1]; ring⟩, fun h ↦ ⟨⟨h.1, ?_⟩, ?_, h.2.1⟩⟩
  · rw [← star_inj, star_zero, ← h.2.2]; simp
  · rw [← h.2.2]; ring

theorem isUnitary_matrixToEnd_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    DaggerCategory.IsUnitary (matrixToEnd M).asHom ↔
      ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 = 1 ∧ ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 = 1 ∧
        conj (M 0 0) * (M 1 0) + conj (M 0 1) * (M 1 1) = 0 := by
  rw [← Matrix.etaExpand_eq M]
  exact isUnitary_matrixToEnd_of_iff_fin_two

namespace Qubit

/-- Pauli-X gate as an endomorphism of `Qubit`. -/
def pauliX : End Qubit := matrixToEnd !![0, 1; 1, 0]

/-- Pauli-Y gate as an endomorphism of `Qubit`. -/
def pauliY : End Qubit := matrixToEnd !![0, -I; I, 0]

/-- Pauli-Z gate as an endomorphism of `Qubit`. -/
def pauliZ : End Qubit := matrixToEnd !![1, 0; 0, -1]

theorem isSelfAdjoint_pauliX : IsSelfAdjoint pauliX := by
  rw [pauliX, isSelfAdjoint_matrixToEnd_fin_two]
  simp

theorem isSelfAdjoint_pauliY : IsSelfAdjoint pauliY := by
  rw [pauliY, isSelfAdjoint_matrixToEnd_fin_two]
  simp

theorem isSelfAdjoint_pauliZ : IsSelfAdjoint pauliZ := by
  rw [pauliZ, isSelfAdjoint_matrixToEnd_fin_two]
  simp

/-- The Pauli-X gate is unitary. -/
instance isUnitary_pauliX : IsUnitary pauliX.asHom := by
  rw [pauliX, isUnitary_matrixToEnd_iff_fin_two]
  simp

/-- The Pauli-Y gate is unitary. -/
instance isUnitary_pauliY : IsUnitary pauliY.asHom := by
  rw [pauliY, isUnitary_matrixToEnd_iff_fin_two]
  simp

/-- The Pauli-Z gate is unitary. -/
instance isUnitary_pauliZ : IsUnitary pauliZ.asHom := by
  rw [pauliZ, isUnitary_matrixToEnd_iff_fin_two]
  simp

/-- Phase shift gate as an endomorphism of `Qubit`. -/
def phaseShift (ϕ : ℝ) : End Qubit := matrixToEnd !![1, 0; 0, exp (ϕ * I)]

/-- Hadamard gate as an endomorphism of `Qubit`. -/
def H : End Qubit := matrixToEnd (((√2)⁻¹ : ℂ) • !![1, 1; 1, -1])

instance isUnitary_H : IsUnitary H.asHom := by
  rw [H, isUnitary_matrixToEnd_iff_fin_two]
  suffices (2⁻¹ : ℝ) + 2⁻¹ = 1 by simpa
  linarith

end Qubit

end Qudit
