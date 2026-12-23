/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CQM.Category.StateOverlap
public import FQFP.CQM.Qudit.Dagger
public import FQFP.CQM.Qudit.Monoidal

/-!
# Scalars and inner products in the qudit category

Evaluation at one identifies categorical scalars with complex numbers. Under this
identification, the scalar action is complex multiplication and the overlap of two
kets is their inner product.
-/

@[expose] public section

open scoped TauCeti.DaggerCategory

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DaggerCategory

namespace Qudit

noncomputable section

/-- Evaluation at `1` identifies categorical scalars with complex numbers. -/
def scalarRingEquiv : Scalar Qudit ≃+* ℂ where
  toFun s := s.asHom.hom (1 : ℂ)
  invFun z := .of (ofHom (.lsmul ℂ ℂ z))
  left_inv s := by ext; simp
  right_inv z := by change z • (1 : ℂ) = z; simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp

/-- Categorical scalar multiplication acts by complex scalar multiplication on linear maps
(Example 2.7). -/
lemma hom_scalar_smul {H K : Qudit} (s : Scalar Qudit) (f : H ⟶ K) :
    (s • f).hom = scalarRingEquiv s • f.hom := by
  apply LinearMap.ext
  intro x
  change (s • f) x = scalarRingEquiv s • f x
  rw [smul_def, comp_apply, comp_apply, leftUnitor_inv_apply, tensorHom_tmul, leftUnitor_hom_apply]
  rfl

/-- In the qudit model the categorical overlap of kets is the complex inner product. -/
theorem scalarRingEquiv_overlap {H : Qudit} (v w : H.state) :
    scalarRingEquiv (CQM.overlap (ketArrow v) (ketArrow w)) = inner ℂ v w := by
  change (ketArrow w ≫ (ketArrow v)†).hom 1 = _
  rw [ketArrow_dagger, hom_ketArrow_comp_braArrow_apply]
  exact mul_one _

/-- A ket is an isometry precisely when its vector has unit norm. -/
theorem isIsometry_ketArrow_iff {H : Qudit} (v : H.state) :
    IsIsometry (ketArrow v) ↔ ‖v‖ = 1 := by
  constructor
  · intro h
    have h1 := norm_hom_of_isIsometry (ketArrow v) (1 : ℂ)
    simpa [ketArrow, ket, norm_smul] using h1
  · intro hv
    rw [isIsometry_iff, ketArrow_dagger, ketArrow_comp_braArrow, inner_self_eq_norm_sq_to_K, hv]
    simpa using ofHom_lsmul_one

/-- Bra addition is the additive structure on linear functionals. -/
theorem braArrow_add {H : Qudit} (v w : H.state) :
    braArrow (v + w) = braArrow v + braArrow w := by
  apply hom_ext
  ext x
  simp [braArrow, bra]

end

end Qudit
