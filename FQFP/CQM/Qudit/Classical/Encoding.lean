/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.CoarseGrain

/-!
# Coherent encoding of classical words

An injective map of basis labels induces an isometry. Partitioning the output
basis by a syndrome gives a projective measurement. The projectors preserve
superpositions within a fibre, including an encoded subspace on which the
syndrome is constant.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory

namespace Qudit

variable {H K : Qudit} {ι κ σ : Type*} [Fintype ι] [Fintype κ]
  (b : OrthonormalBasis ι ℂ H.state) (c : OrthonormalBasis κ ℂ K.state) (f : ι ↪ κ)

/-- Encode each basis label by a distinct output word, extending linearly. -/
def basisEmbedding : H ⟶ K :=
  let V := b.toBasis.constr ℂ (c ∘ f)
  have hV : V ∘ b.toBasis = c ∘ f := funext (b.toBasis.constr_basis ℂ _)
  ofLinearIsometry (V.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (by rw [hV]; exact c.orthonormal.comp f f.injective))

instance : IsIsometry (basisEmbedding b c f) := by
  unfold basisEmbedding
  infer_instance

/-- Encoding a basis vector gives its designated codeword with no phase change. -/
theorem basisEmbedding_apply (i : ι) : (basisEmbedding b c f).hom (b i) = c (f i) :=
  b.toBasis.constr_basis ℂ (c ∘ f) i

variable [Fintype σ] [DecidableEq σ] (g : κ → σ)

namespace POVM

/-- The effect of a grouped basis outcome selects the whole corresponding fibre. -/
lemma coarseGrain_ofBasis_apply (s : σ) (k : κ) :
    ((ofBasis c).coarseGrain g).op s (c k) = if g k = s then c k else 0 := by
  classical
  simp [coarseGrain, ofBasis, Operator.outer_apply, c.inner_eq_ite]

/-- Grouping the effects of a basis measurement gives orthogonal projections. -/
theorem isStarProjection_coarseGrain_ofBasis (s : σ) :
    IsStarProjection (((ofBasis c).coarseGrain g).op s) := by
  refine ⟨?_, (((ofBasis c).coarseGrain g).positive s).adjoint_eq⟩
  apply c.toBasis.ext
  intro k
  change ((ofBasis c).coarseGrain g).op s (((ofBasis c).coarseGrain g).op s (c k)) =
    ((ofBasis c).coarseGrain g).op s (c k)
  by_cases hk : g k = s <;> simp [coarseGrain_ofBasis_apply, hk]

/-- A constant syndrome leaves the whole code subspace intact on the selected branch. -/
theorem coarseGrain_ofBasis_comp_basisEmbedding {t : σ} (h : ∀ i, g (f i) = t) (s : σ) :
    ((ofBasis c).coarseGrain g).op s ∘ₗ (basisEmbedding b c f).hom =
      (if s = t then 1 else 0 : ℂ) • (basisEmbedding b c f).hom := by
  apply b.toBasis.ext
  intro i
  by_cases hs : s = t
  · simp [basisEmbedding_apply, coarseGrain_ofBasis_apply, h, hs]
  · simp [basisEmbedding_apply, coarseGrain_ofBasis_apply, h, hs, Ne.symm hs]

end POVM

end Qudit
