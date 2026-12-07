/-
Copyright (c) 2025 Leonardo A Lessa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo A Lessa
-/

/-
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/States/Entanglement.lean: the reduced density of the maximally entangled state.

QuantumInfo/States/Pure/Braket.lean: the normalized maximally entangled vector in a basis
used to realize that state in the qudit model.
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Rodolfo Soldati

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Purification.Mixture

/-!
# Maximally entangled pairs

The equally weighted purification of a basis ensemble has a maximally mixed
marginal on either copy of the state space.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit.UnitState

variable {H A : Qudit} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The normalized sum of equally labelled basis tensors of two copies of a qudit. -/
def maximallyEntangled (b : OrthonormalBasis ι ℂ H.state) : UnitState (H ⊗ H) :=
  purifyMixture b (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [Fintype.card_ne_zero]) (ofBasis b)

/-- In the defining basis the common diagonal amplitude is the inverse square root of dimension. -/
lemma coe_maximallyEntangled (b : OrthonormalBasis ι ℂ H.state) :
    (maximallyEntangled b).val =
      ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) • ∑ i, b i ⊗ₜ[ℂ] b i := by
  simp only [maximallyEntangled, purifyMixture, coe_ofBasis, Real.sqrt_inv, Complex.ofReal_inv,
    TensorProduct.smul_tmul', Finset.smul_sum]

/-- Discarding one half of the maximally entangled vector gives the maximally mixed state. -/
lemma partialTraceRight_pure_maximallyEntangled (b : OrthonormalBasis ι ℂ H.state) :
    (Density.pure (maximallyEntangled b)).partialTraceRight =
      Density.maximallyMixed H (by
        rw [Module.finrank_eq_card_basis b.toBasis]
        exact Fintype.card_ne_zero) := by
  rw [maximallyEntangled, partialTraceRight_pure_purifyMixture]
  apply Density.ext
  rw [Density.op_mixture, Density.op_maximallyMixed, Module.finrank_eq_card_basis b.toBasis]
  simp only [Density.op_pure, coe_ofBasis, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.smul_sum]
  congr 1
  simpa using Operator.sum_outer_basis b (1 : Operator H)

/-- The reference half of a maximally entangled input is maximally mixed. -/
lemma partialTraceLeft_pure_maximallyEntangled (b : OrthonormalBasis ι ℂ A.state) :
    (Density.pure (maximallyEntangled b)).partialTraceLeft =
      Density.maximallyMixed A (by
        rw [Module.finrank_eq_card_basis b.toBasis]
        exact Fintype.card_ne_zero) := by
  rw [← partialTraceRight_pure_maximallyEntangled b]
  apply Density.ext
  simp only [Density.op_partialTraceLeft, Density.op_partialTraceRight, Density.op_pure,
    coe_maximallyEntangled]
  rw [Operator.outer_smul_self (H := A ⊗ A), map_smul, map_smul,
    Operator.partialTraceLeft_outer_sum_basis b, Operator.partialTraceRight_outer_sum_basis b]

end Qudit.UnitState
