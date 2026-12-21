/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.InnerProductSpace.Gram

/-!
# Isometric extension for vector families

The two families need not be bases, independent or even finitely indexed.
-/

public section

/-- Completeness of an operator family is equivalent to resolution of every inner product. -/
theorem LinearMap.sum_adjoint_comp_eq_one_iff_inner {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [Fintype ι] (A : ι → E →ₗ[𝕜] F) :
    (∑ i, (A i).adjoint ∘ₗ A i = 1) ↔
      ∀ x y, inner 𝕜 x y = ∑ i, inner 𝕜 (A i x) (A i y) := by
  have he (x y) : inner 𝕜 x ((∑ i, (A i).adjoint ∘ₗ A i) y) =
      ∑ i, inner 𝕜 (A i x) (A i y) := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum,
      LinearMap.adjoint_inner_right]
  constructor
  · intro h x y
    rw [← he, h]
    rfl
  · intro h
    exact LinearMap.ext fun y => ext_inner_left 𝕜 fun x => (he x y).trans (h x y).symm

/-- Two vector families with identical Gram entries are related by a linear isometry
whenever the ambient dimensions allow it. -/
theorem exists_linearIsometry_of_inner_eq {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (x : ι → E) (y : ι → F) (h : ∀ i j, inner 𝕜 (x i) (x j) = inner 𝕜 (y i) (y j))
    (hdim : Module.finrank 𝕜 E ≤ Module.finrank 𝕜 F) :
    ∃ V : E →ₗᵢ[𝕜] F, ∀ i, V (x i) = y i := by
  let f := Finsupp.linearCombination 𝕜 x
  let g := Finsupp.linearCombination 𝕜 y
  obtain ⟨V, hV⟩ := f.exists_linearIsometry_comp_eq g (by
    intro a b
    simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]) hdim
  refine ⟨V, fun i => ?_⟩
  simpa only [f, g, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearIsometry.coe_toLinearMap] using LinearMap.congr_fun hV (Finsupp.single i 1)
