/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.Pauli

/-! # Check the physical range and normalization of diagonal qubit noise -/

open Qudit Qudit.QuantumChannel Convexity

namespace FQFP.Audit

/-- State the condition on arbitrary densities, including the center and the sphere. -/
theorem diagonalQubitNoise (x y z : ℝ) :
    (∃ Φ : QuantumChannel Qubit Qubit, ∀ ρ : Density Qubit,
      (Φ.map ρ).blochVector.val 0 = x * ρ.blochVector.val 0 ∧
      (Φ.map ρ).blochVector.val 1 = y * ρ.blochVector.val 1 ∧
      (Φ.map ρ).blochVector.val 2 = z * ρ.blochVector.val 2) ↔
      |x + y| ≤ 1 + z ∧ |x - y| ≤ 1 - z := by
  refine Iff.trans ?_ (exists_hasBlochScale_iff ![x, y, z])
  constructor
  · rintro ⟨Φ, h⟩
    refine ⟨Φ, fun r i => ?_⟩
    have hr := h r.density
    rw [BlochBall.blochVector_density] at hr
    fin_cases i
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2
  · rintro ⟨Φ, h⟩
    refine ⟨Φ, fun ρ => ?_⟩
    have hr := h ρ.blochVector
    rw [Density.density_blochVector] at hr
    exact ⟨hr 0, hr 1, hr 2⟩

/-- The probability of each Pauli error is independent of the input state. -/
theorem pauliReconstruction (Φ : QuantumChannel Qubit Qubit) (d : Fin 3 → ℝ)
    (h : ∀ (r : BlochBall) (i : Fin 3), (Φ.map r.density).blochVector.val i = d i * r.val i) :
    (∃! p : StdSimplex ℝ (Fin 4), Φ = pauli p) ∧
    ∀ p : StdSimplex ℝ (Fin 4), Φ = pauli p ↔
      (p.weights : Fin 4 → ℝ) = ![(1 + d 0 + d 1 + d 2) / 4, (1 + d 0 - d 1 - d 2) / 4,
        (1 - d 0 + d 1 - d 2) / 4, (1 - d 0 - d 1 + d 2) / 4] :=
  ⟨HasBlochScale.existsUnique_pauli h, HasBlochScale.eq_pauli_iff h⟩

/-- A negative uniform scale is allowed. In the replacement model the total
probability of a nonidentity Pauli is three quarters of the replacement rate. -/
theorem qubitIsotropicNoise (t p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ((∃ Φ : QuantumChannel Qubit Qubit, ∀ (r : BlochBall) (i : Fin 3),
      (Φ.map r.density).blochVector.val i = t * r.val i) ↔ -1 / 3 ≤ t ∧ t ≤ 1) ∧
    ∀ w : StdSimplex ℝ (Fin 4), depolarizing Qubit (by simp [Qubit]) p hp hp' = pauli w ↔
      (w.weights : Fin 4 → ℝ) = ![1 - 3 * p / 4, p / 4, p / 4, p / 4] :=
  ⟨exists_hasBlochScale_const_iff t, depolarizing_eq_pauli_iff p hp hp'⟩

end FQFP.Audit
