/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Register.Spin
public import FQFP.QuantumProgram.Register.Permutation
public import FQFP.CQM.Qudit.FiniteMode

/-!
# Observables diagonal in the occupation basis

Functions of the occupation word describe arbitrary diagonal interactions.
Single-site and pair observables also have local formulas, so stating a many-body
Hamiltonian does not require enumerating basis configurations.
-/

@[expose] public noncomputable section

open Qudit

namespace QuantumProgram.Spin

variable {n : ℕ}

/-- A real function of all occupations, with the original site indexing. -/
def diagonal (f : (Fin n → Fin 2) → ℝ) : Observable (qubitMemory n) :=
  Observable.diagonal (registerBasis (ZBasis 2) n) f

theorem diagonal_apply (f : (Fin n → Fin 2) → ℝ) (b : Fin n → Fin 2) :
    (diagonal f).val (zProduct b).val = (f b : ℂ) • (zProduct b).val := by
  simpa only [registerBasis_apply] using!
    Observable.diagonal_apply (registerBasis (ZBasis 2) n) f b

/-- Identify an operator by its action on the occupation basis. -/
theorem eq_diagonal_of_apply {A : Operator (qubitMemory n)} (f : (Fin n → Fin 2) → ℝ)
    (h : ∀ b, A (zProduct b).val = (f b : ℂ) • (zProduct b).val) :
    A = (diagonal f).val := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro b
  rw [OrthonormalBasis.coe_toBasis, registerBasis_apply]
  exact (h b).trans (diagonal_apply f b).symm

theorem diagonal_mul (f g : (Fin n → Fin 2) → ℝ) :
    (diagonal f).val * (diagonal g).val = (diagonal (f * g)).val := by
  apply eq_diagonal_of_apply
  intro b
  rw [mul_apply_eq_comp, diagonal_apply, map_smul, diagonal_apply, smul_smul,
    Pi.mul_apply, Complex.ofReal_mul, mul_comm]

theorem occupation_eq_diagonal (i : Fin n) :
    occupation i = diagonal (fun b => (b i).val) := by
  apply Subtype.ext
  apply eq_diagonal_of_apply
  intro b
  rw [occupation_apply_zProduct]
  generalize b i = k
  fin_cases k <;> simp

theorem commute_occupation (i j : Fin n) : Commute (occupation i).val (occupation j).val := by
  rw [occupation_eq_diagonal, occupation_eq_diagonal]
  exact (diagonal_mul _ _).trans ((congrArg (fun f => (diagonal f).val) (mul_comm _ _)).trans
    (diagonal_mul _ _).symm)

/-- Joint occupation of two sites, including the coincident-site case. -/
def occupationPair (i j : Fin n) : Observable (qubitMemory n) :=
  ⟨_, ((occupation i).prop.commute_iff (occupation j).prop).mp (commute_occupation i j)⟩

theorem occupationPair_val (i j : Fin n) :
    (occupationPair i j).val = (occupation i).val * (occupation j).val := rfl

theorem occupationPair_eq_diagonal (i j : Fin n) :
    occupationPair i j = diagonal (fun b => (b i).val * (b j).val) := by
  apply Subtype.ext
  rw [occupationPair_val, occupation_eq_diagonal, occupation_eq_diagonal, diagonal_mul]
  rfl

end QuantumProgram.Spin
