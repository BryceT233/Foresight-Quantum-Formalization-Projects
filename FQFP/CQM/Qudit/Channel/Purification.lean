/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Basic
public import FQFP.CQM.Qudit.State.Purification.Basic
public import FQFP.CQM.Qudit.State.StrictPositivity
import FQFP.CQM.Qudit.Channel.ChoiState

/-!
# Channel tomography with one purification

A pure probe with full input support distinguishes channels, even when its reference
has a different dimension. Vectorizing the probe gives a linear map from the reference
onto the input. Its right inverse lets us cancel the preprocessing in the Choi test.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit.QuantumChannel

variable {H K R : Qudit}

/-- A single pure probe with full-rank input marginal suffices for channel equality. -/
theorem ext_map_purification {Φ Ψ : QuantumChannel H K} (ψ : UnitState (H ⊗ R))
    (hψ : IsStrictlyPositive (Density.pure ψ).partialTraceRight.op)
    (h : (Φ.tensor (id R)).map (Density.pure ψ) = (Ψ.tensor (id R)).map (Density.pure ψ)) :
    Φ = Ψ := by
  let b := stdOrthonormalBasis ℂ R.state
  let f : R.state →ₗ[ℂ] H.state := Superoperator.unvectorize b ψ.val
  have hc : Superoperator.choi b (Superoperator.conjugate f) = (Density.pure ψ).op := by
    rw [Superoperator.choi_conjugate, Superoperator.vectorize_unvectorize, Density.op_pure]
  have hm : f ∘ₗ f.adjoint = (Density.pure ψ).partialTraceRight.op := by
    rw [Density.op_partialTraceRight, ← hc, Superoperator.partialTraceRight_choi]
    rfl
  obtain ⟨A, hA⟩ := hψ.isUnit.exists_right_inv
  let g := f.adjoint ∘ₗ A
  have hg : f ∘ₗ g = LinearMap.id := by
    rw [← hm] at hA
    exact hA
  have hs : Function.Surjective (Superoperator.conjugate f) := by
    intro X
    refine ⟨Superoperator.conjugate g X, ?_⟩
    rw [← LinearMap.comp_apply, ← Superoperator.conjugate_comp, hg, Superoperator.conjugate_id]
    rfl
  apply QuantumChannel.ext
  apply (LinearMap.cancel_right hs).mp
  apply Superoperator.choi_injective b
  rw [Superoperator.choi_comp, Superoperator.choi_comp, hc]
  exact congrArg Density.op h

end Qudit.QuantumChannel
