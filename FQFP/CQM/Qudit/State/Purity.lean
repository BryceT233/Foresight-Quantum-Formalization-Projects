/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Spectral.Tensor
public import FQFP.CQM.Qudit.State.TensorPower

/-! # Purity of finite-dimensional quantum states -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {A B : Qudit}

/-- The purity of a density operator, equal to the sum of its squared eigenvalues. -/
def Density.purity (ρ : Density A) : ℝ := (LinearMap.trace ℂ A.state (ρ.op ^ 2)).re

lemma Density.purity_eq_sum_sq (ρ : Density A) : ρ.purity = ∑ i, ρ.eigenvalue i ^ 2 := by
  rw [purity, LinearMap.trace_eq_sum_inner _ ρ.eigenbasis, Complex.re_sum]
  simp only [sq, mul_apply_eq_comp, ρ.apply_eigenbasis, map_smul, inner_smul_right,
    ρ.eigenbasis.inner_eq_one, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma Density.purity_nonneg (ρ : Density A) : 0 ≤ ρ.purity := by
  rw [ρ.purity_eq_sum_sq]
  positivity

/-- The maximally mixed state has purity reciprocal to the register dimension. -/
lemma Density.purity_maximallyMixed (A : Qudit) (h : Module.finrank ℂ A.state ≠ 0) :
    (Density.maximallyMixed A h).purity = (Module.finrank ℂ A.state : ℝ)⁻¹ := by
  rw [purity, Density.op_maximallyMixed, sq, smul_mul_assoc, mul_smul_comm, one_mul, map_smul,
    map_smul, LinearMap.trace_one]
  simp [h]

/-- Purity multiplies for independently prepared states. -/
lemma Density.purity_tensor (ρ : Density A) (σ : Density B) :
    (ρ.tensor σ).purity = ρ.purity * σ.purity := by
  obtain ⟨e, he⟩ := ρ.exists_equiv_eigenvalue_tensor σ
  simp only [purity_eq_sum_sq, ← e.sum_comp, Fintype.sum_prod_type, he, mul_pow,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Purity multiplies over every tensor power, with empty product one. -/
lemma Density.purity_tensorCopies (ρ : Density A) (n : ℕ) :
    (ρ.tensorCopies n).purity = ρ.purity ^ n := by
  induction n with
  | zero =>
    change Density.tensorUnit.purity = _
    rw [Density.purity, Density.op_tensorUnit, one_pow, LinearMap.trace_one]
    simp [state_tensorUnit]
  | succ n ih =>
    exact (ρ.purity_tensor (ρ.tensorCopies n)).trans (by rw [ih, pow_succ'])

/-- Purity of an independent block of positive length. -/
lemma Density.purity_tensorPower (ρ : Density A) (n : ℕ) :
    (ρ.tensorCopies (n + 1)).purity = ρ.purity ^ (n + 1) :=
  ρ.purity_tensorCopies (n + 1)

end Qudit
