/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Contraction of Hilbert-space tensors

The adjoint of insertion into the left tensor factor contracts that factor.
Contraction commutes with maps on the right, and the contractions determine the tensor.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Contracting the left tensor factor commutes with a linear map on the right factor. -/
lemma adjoint_mk_comp_lTensor (f : F →ₗ[𝕜] G) (x : E) :
    (mk 𝕜 E G x).adjoint ∘ₗ f.lTensor E = f ∘ₗ (mk 𝕜 E F x).adjoint := by
  apply LinearMap.adjoint.injective
  simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.adjoint_lTensor,
    LinearMap.lTensor_comp_mk]

/-- Two tensors agree if all contractions against vectors in the left factor agree. -/
lemma ext_of_adjoint_mk {v w : E ⊗[𝕜] F}
    (h : ∀ x, (mk 𝕜 E F x).adjoint v = (mk 𝕜 E F x).adjoint w) : v = w := by
  apply TensorProduct.ext_iff_inner_left.mpr
  intro x y
  simpa only [LinearMap.adjoint_inner_right, mk_apply] using congrArg (inner 𝕜 y) (h x)

end TensorProduct
