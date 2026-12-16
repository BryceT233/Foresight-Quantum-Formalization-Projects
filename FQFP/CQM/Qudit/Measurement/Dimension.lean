/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Capacity/Capacity.lean: the dimension bounds motivate the local
decoding inequalities below.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.POVM
public import FQFP.CQM.Qudit.State.Spectral.Basic

/-! # Dimension bounds on decoding probabilities -/

public noncomputable section

namespace Qudit

variable {H : Qudit}

/-- The expectation of a positive operator in any density is bounded by its trace. -/
lemma Density.expectation_le_trace (ρ : Density H) {A : Operator H} (hA : A.IsPositive) :
    ρ.expectation A ≤ A.trace.re := by
  change (LinearMap.trace ℂ H.state (A * ρ.op)).re ≤ (LinearMap.trace ℂ H.state A).re
  rw [LinearMap.trace_eq_sum_inner _ ρ.eigenbasis, LinearMap.trace_eq_sum_inner A ρ.eigenbasis,
    Complex.re_sum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_apply_eq_comp, ρ.apply_eigenbasis, map_smul, inner_smul_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_of_le_one_left (hA.re_inner_nonneg_right _) (ρ.eigenvalue_le_one i)

/-- Distinct successful outcomes may leave other outcomes for decoding failures. -/
theorem POVM.sum_probability_embedding_le_finrank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : POVM H κ) (e : ι ↪ κ) (ρ : ι → Density H) :
    ∑ i, M.probability (ρ i) (e i) ≤ Module.finrank ℂ H.state := by
  calc
    _ ≤ ∑ i, (M.op (e i)).trace.re :=
      Finset.sum_le_sum fun i _ => (ρ i).expectation_le_trace (M.positive _)
    _ = ∑ j ∈ Finset.univ.map e, (M.op j).trace.re := by rw [Finset.sum_map]
    _ ≤ ∑ j, (M.op j).trace.re :=
      Finset.sum_le_univ_sum_of_nonneg fun j => (M.positive j).re_trace_nonneg
    _ = _ := by rw [← Complex.re_sum, ← map_sum, M.sum_op, LinearMap.trace_one]; simp

/-- For one state per message, the sum of correct decoding probabilities is at most the
dimension of the system being measured. -/
theorem POVM.sum_probability_le_finrank {ι : Type*} [Fintype ι] (M : POVM H ι)
    (ρ : ι → Density H) : ∑ i, M.probability (ρ i) i ≤ Module.finrank ℂ H.state :=
  M.sum_probability_embedding_le_finrank (Function.Embedding.refl _) ρ

end Qudit
