/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.HilbCat
public import FQFP.CQM.Qudit.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Finite-dimensional Hilbert spaces as qudits

`Qudit.toHilbCat` embeds qudits fully faithfully into Hilbert spaces and preserves
the dagger. Its essential image consists of the finite-dimensional objects.
The inverse on morphisms forgets continuity, which is automatic in finite dimension.
-/

@[expose] public noncomputable section

open scoped TauCeti.DaggerCategory

open CategoryTheory DaggerCategory

namespace Qudit

/-- Regard a qudit and its linear maps as a Hilbert space and continuous linear maps. -/
def toHilbCat : Qudit ⥤ HilbCat where
  obj H := HilbCat.of H.state
  map f := HilbCat.ofHom f.hom.toContinuousLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting continuity gives the inverse on each hom-set. -/
def fullyFaithfulToHilbCat : toHilbCat.FullyFaithful where
  preimage f := ofHom f.hom.toLinearMap
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : toHilbCat.Full := fullyFaithfulToHilbCat.full

instance : toHilbCat.Faithful := fullyFaithfulToHilbCat.faithful

/-- The embedding retains the finite dimension of the state space. -/
instance (H : Qudit) : FiniteDimensional ℂ (toHilbCat.obj H) := H.finiteDim

variable {H K : Qudit}

/-- The embedding acts on vectors by the original linear map. -/
lemma toHilbCat_map_apply (f : H ⟶ K) (x : H.state) : toHilbCat.map f x = f x := rfl

/-- The Hilbert space adjoint agrees with the qudit dagger. -/
lemma toHilbCat_map_dagger (f : H ⟶ K) : toHilbCat.map f† = (toHilbCat.map f)† :=
  HilbCat.hom_ext (LinearMap.adjoint_toContinuousLinearMap f.hom)

/-- The embedding preserves and reflects isometries. -/
theorem isIsometry_toHilbCat_map_iff (f : H ⟶ K) :
    IsIsometry (toHilbCat.map f) ↔ IsIsometry f := by
  rw [isIsometry_iff, isIsometry_iff, ← toHilbCat_map_dagger, ← toHilbCat.map_comp,
    ← toHilbCat.map_id, toHilbCat.map_injective_iff]

/-- The embedding preserves and reflects unitaries. -/
theorem isUnitary_toHilbCat_map_iff (f : H ⟶ K) :
    IsUnitary (toHilbCat.map f) ↔ IsUnitary f := by
  simp only [isUnitary_iff, ← toHilbCat_map_dagger, ← toHilbCat.map_comp,
    ← toHilbCat.map_id, toHilbCat.map_injective_iff]

/-- A Hilbert space comes from a qudit up to isomorphism exactly in finite dimension. -/
theorem toHilbCat_essImage_iff (X : HilbCat) :
    toHilbCat.essImage X ↔ FiniteDimensional ℂ X := by
  constructor
  · rintro ⟨H, ⟨e⟩⟩
    exact (HilbCat.linearEquivOfIso e).finiteDimensional
  · intro h
    exact ⟨of X, ⟨Iso.refl X⟩⟩

end Qudit
