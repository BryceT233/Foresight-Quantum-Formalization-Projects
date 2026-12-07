/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
Physlib reference for support inclusion under products and partial trace.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Entropy/Relative.lean
QuantumInfo/Entropy/DPI.lean

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Support
public import FQFP.CQM.Qudit.State.TensorPower

/-!
# Supports of bipartite density operators

A vector in a marginal kernel annihilates every tensor with that vector.
Consequently every bipartite state is supported on the tensor product of its marginals.

## Main results

* `Qudit.Density.absolutelyContinuous_tensor_marginals`: support on the product of the marginals.
* `Qudit.Density.AbsolutelyContinuous.partialTraceRight`: discarding preserves support inclusion.
* `Qudit.Density.absolutelyContinuous_tensor_iff`: tensor support inclusion is componentwise.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace Qudit.Density

noncomputable section

variable {H K : Qudit}

/-- A left marginal kernel vector annihilates every tensor containing that vector. -/
lemma apply_tmul_eq_zero_of_partialTraceRight (ρ : Density (H ⊗ K))
    (x : H.state) (y : K.state) (hx : ρ.partialTraceRight.op x = 0) :
    ρ.op (x ⊗ₜ[ℂ] y) = 0 := by
  let b := stdOrthonormalBasis ℂ K.state
  have hs := congrArg Complex.re (Operator.inner_partialTraceRight b ρ.op x x)
  change (inner ℂ x (ρ.partialTraceRight.op x)).re = _ at hs
  rw [hx, inner_zero_right, Complex.zero_re, Complex.re_sum] at hs
  have hn (i) : 0 ≤ (inner ℂ (x ⊗ₜ[ℂ] b i) (ρ.op (x ⊗ₜ[ℂ] b i))).re :=
    ρ.positive.re_inner_nonneg_right _
  have hz (i) : ρ.op (x ⊗ₜ[ℂ] b i) = 0 := by
    apply (ρ.op.apply_eq_zero_iff_re_inner_eq_zero ρ.positive _).mpr
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hs.symm i (Finset.mem_univ i)
  calc
    _ = ρ.op (x ⊗ₜ[ℂ] (∑ i, b.repr y i • b i)) := by rw [b.sum_repr]
    _ = 0 := by simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

/-- A vector is in the left marginal's kernel exactly when all tensors with it are annihilated. -/
lemma partialTraceRight_apply_eq_zero_iff (ρ : Density (H ⊗ K)) (x : H.state) :
    ρ.partialTraceRight.op x = 0 ↔ ∀ y : K.state, ρ.op (x ⊗ₜ[ℂ] y) = 0 := by
  refine ⟨fun hx y => ρ.apply_tmul_eq_zero_of_partialTraceRight x y hx, fun hx => ?_⟩
  rw [ρ.partialTraceRight.op.apply_eq_zero_iff_re_inner_eq_zero ρ.partialTraceRight.positive,
    op_partialTraceRight, Operator.inner_partialTraceRight (stdOrthonormalBasis ℂ K.state)]
  simp only [hx, inner_zero_right, Finset.sum_const_zero, Complex.zero_re]

/-- A right marginal kernel vector annihilates every tensor containing that vector. -/
lemma apply_tmul_eq_zero_of_partialTraceLeft (ρ : Density (H ⊗ K))
    (x : H.state) (y : K.state) (hy : ρ.partialTraceLeft.op y = 0) :
    ρ.op (x ⊗ₜ[ℂ] y) = 0 := by
  rw [← ρ.partialTraceRight_map_braiding] at hy
  have hz := (ρ.map (β_ H K).hom).apply_tmul_eq_zero_of_partialTraceRight y x hy
  change (ρ.map (β_ H K).hom).op ((β_ H K).hom.hom (x ⊗ₜ[ℂ] y)) = 0 at hz
  rw [op_map_apply] at hz
  exact hom_injective_of_isIsometry (β_ H K).hom (hz.trans (map_zero _).symm)

/-- Every bipartite state is supported on the tensor product of its marginals. -/
lemma absolutelyContinuous_tensor_marginals (ρ : Density (H ⊗ K)) :
    ρ.AbsolutelyContinuous (ρ.partialTraceRight.tensor ρ.partialTraceLeft) := by
  rw [absolutelyContinuous_iff_of_right_eigenbasis ρ _
    (ρ.partialTraceRight.eigenbasis.tensorProduct ρ.partialTraceLeft.eigenbasis)
    (fun i => ρ.partialTraceRight.eigenvalue i.1 * ρ.partialTraceLeft.eigenvalue i.2)
    (ρ.partialTraceRight.tensor_apply_eigenbasis ρ.partialTraceLeft)]
  rintro ⟨i, j⟩ hij
  rw [OrthonormalBasis.tensorProduct_apply]
  rcases mul_eq_zero.mp hij with hi | hj
  · apply ρ.apply_tmul_eq_zero_of_partialTraceRight
    rw [ρ.partialTraceRight.apply_eigenbasis, hi, Complex.ofReal_zero, zero_smul]
  · apply ρ.apply_tmul_eq_zero_of_partialTraceLeft
    rw [ρ.partialTraceLeft.apply_eigenbasis, hj, Complex.ofReal_zero, zero_smul]

/-- Discarding the right system preserves absolute continuity. -/
lemma AbsolutelyContinuous.partialTraceRight {ρ σ : Density (H ⊗ K)}
    (h : ρ.AbsolutelyContinuous σ) : ρ.partialTraceRight.AbsolutelyContinuous σ.partialTraceRight :=
  fun x hx => (ρ.partialTraceRight_apply_eq_zero_iff x).mpr
    fun y => h (σ.apply_tmul_eq_zero_of_partialTraceRight x y hx)

/-- Discarding the left system preserves absolute continuity. -/
lemma AbsolutelyContinuous.partialTraceLeft {ρ σ : Density (H ⊗ K)}
    (h : ρ.AbsolutelyContinuous σ) :
    ρ.partialTraceLeft.AbsolutelyContinuous σ.partialTraceLeft := by
  rw [← ρ.partialTraceRight_map_braiding, ← σ.partialTraceRight_map_braiding]
  exact ((ρ.absolutelyContinuous_map_iff σ (β_ H K).hom).mpr h).partialTraceRight

/-- Tensoring two absolutely continuous pairs preserves absolute continuity. -/
lemma AbsolutelyContinuous.tensor {ρ σ : Density H} {τ ω : Density K}
    (hρ : ρ.AbsolutelyContinuous σ) (hτ : τ.AbsolutelyContinuous ω) :
    (ρ.tensor τ).AbsolutelyContinuous (σ.tensor ω) := by
  rw [absolutelyContinuous_iff_support_le]
  change LinearMap.range (TensorProduct.map ρ.op τ.op) ≤
    LinearMap.range (TensorProduct.map σ.op ω.op)
  simp only [TensorProduct.range_map]
  exact Submodule.map₂_le_map₂ ((ρ.absolutelyContinuous_iff_support_le σ).mp hρ)
    ((τ.absolutelyContinuous_iff_support_le ω).mp hτ)

/-- Tensor support inclusion holds exactly when it holds in both factors. -/
lemma absolutelyContinuous_tensor_iff (ρ σ : Density H) (τ ω : Density K) :
    (ρ.tensor τ).AbsolutelyContinuous (σ.tensor ω) ↔
      ρ.AbsolutelyContinuous σ ∧ τ.AbsolutelyContinuous ω := by
  constructor
  · intro h
    exact ⟨by simpa only [partialTraceRight_tensor] using h.partialTraceRight,
      by simpa only [partialTraceLeft_tensor] using h.partialTraceLeft⟩
  · rintro ⟨hρ, hτ⟩
    exact hρ.tensor hτ

/-- Absolute continuity is preserved by taking the same number of independent copies. -/
lemma AbsolutelyContinuous.tensorCopies {ρ σ : Density H} (h : ρ.AbsolutelyContinuous σ) :
    ∀ n : ℕ, (ρ.tensorCopies n).AbsolutelyContinuous (σ.tensorCopies n)
  | 0 => AbsolutelyContinuous.refl _
  | n + 1 => h.tensor (h.tensorCopies n)

end

end Qudit.Density
