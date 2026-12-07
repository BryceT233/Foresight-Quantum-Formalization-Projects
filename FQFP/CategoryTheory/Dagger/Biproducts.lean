/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CategoryTheory.Dagger.Basic
public import FQFP.CategoryTheory.Semiadditive.Biproducts
public import FQFP.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Dagger biproducts

For a dagger biproduct, each projection is the dagger of its injection.
The dagger condition is carried by an explicit bilimit bicone.

## Main definitions

* `Limits.Bicone.IsDagger` and `Limits.BinaryBicone.IsDagger` give the condition on a bicone.
* `DaggerBiproductData` and `HasDaggerBiproduct` package a witness and its existence.
* `DaggerBinaryBiproductData` and `HasDaggerBinaryBiproduct` are the binary versions.

## Main results

* `Limits.Bicone.dagger_desc` and `Limits.Bicone.dagger_matrix` compute adjoints of rows and
  matrices.
* `Limits.Bicone.isUnitary_iso` and `Limits.BinaryBicone.isUnitary_iso` compare normalized
  bicones.
* `dagger_add` shows that the dagger distributes over addition using a binary dagger biproduct.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Limits.Bicone

open DaggerCategory

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

variable {ι : Type*} {F : ι → C} (b : Bicone F)

section Dagger

variable [DaggerCategory C]

/-- A bicone is a dagger bicone when each injection is the dagger of its projection. -/
class IsDagger {ι : Type*} {F : ι → C} (b : Bicone F) : Prop where
  /-- The injection and projection at each index are adjoints. -/
  dagger_ι (i : ι) : (b.ι i)† = b.π i

variable [b.IsDagger]

/-- The projection of a dagger bicone is the dagger of its injection. -/
@[simp]
lemma IsDagger.dagger_π (i : ι) : (b.π i)† = b.ι i := by
  simpa only [involutive_dagger] using (congrArg dagger (IsDagger.dagger_ι (b := b) i)).symm

/-- Dagger turns the limiting projections of a dagger bicone into colimiting injections. -/
def isBilimitOfIsLimit (ht : IsLimit b.toCone) : b.IsBilimit := by
  refine ⟨ht, Cofan.IsColimit.mk _ (fun s => (Fan.IsLimit.lift ht fun i => (s.inj i)†)†) ?_ ?_⟩
  · intro s i
    change b.ι i ≫ (Fan.IsLimit.lift ht (fun j => (s.inj j)†))† = s.inj i
    have h : Fan.IsLimit.lift ht (fun j => (s.inj j)†) ≫ b.π i = (s.inj i)† :=
      Fan.IsLimit.fac ht _ i
    simpa only [dagger_comp, IsDagger.dagger_π, involutive_dagger] using congrArg dagger h
  · intro s m hm
    apply (daggerEquiv b.pt s.pt).injective
    change m† = (Fan.IsLimit.lift ht (fun i => (s.inj i)†))††
    rw [involutive_dagger]
    refine ht.uniq (Fan.mk s.pt fun i => (s.inj i)†) m† ?_
    intro i
    have h : b.ι i.as ≫ m = s.inj i.as := hm i.as
    change m† ≫ b.π i.as = (s.inj i.as)†
    simpa only [dagger_comp, IsDagger.dagger_ι] using congrArg dagger h

end Dagger

variable (hb : b.IsBilimit)

section Dagger

variable [DaggerCategory C]
variable [b.IsDagger]

/-- Dagger exchanges the row and column maps of an explicit dagger biproduct. -/
theorem dagger_desc {X : C} (x : ∀ i, F i ⟶ X) :
    (b.desc hb x)† = b.lift hb (fun i ↦ (x i)†) := by
  apply hb.isLimit.hom_ext
  intro i
  change (b.desc hb x)† ≫ b.π i.as = b.lift hb (fun i ↦ (x i)†) ≫ b.π i.as
  rw [lift_π, ← IsDagger.dagger_ι (b := b) i.as, ← dagger_comp, ι_desc]

/-- Dagger exchanges the column and row maps of an explicit dagger biproduct. -/
theorem dagger_lift {X : C} (x : ∀ i, X ⟶ F i) :
    (b.lift hb x)† = b.desc hb (fun i ↦ (x i)†) := by
  have h := congrArg dagger (b.dagger_desc hb (fun i ↦ (x i)†))
  simpa only [involutive_dagger] using h.symm

end Dagger

section Matrix

variable {κ : Type*} {G : κ → C} (c : Bicone G) (hc : c.IsBilimit)

section Dagger

variable [DaggerCategory C] [b.IsDagger] [c.IsDagger]

/-- The dagger of a map of dagger bicones transposes and daggers its entries. -/
theorem dagger_entry (x : b.pt ⟶ c.pt) (i : ι) (j : κ) :
    c.entry b x† j i = (b.entry c x i j)† := by
  simp only [entry, dagger_comp, IsDagger.dagger_ι, IsDagger.dagger_π, Category.assoc]

/-- The matrix assembled from daggered entries is the dagger of the original matrix. -/
theorem dagger_matrix (m : ∀ i j, F i ⟶ G j) :
    (b.matrix hb c hc m)† =
      c.matrix hc b hb (fun j i ↦ (m i j)†) := by
  apply hb.isLimit.hom_ext
  intro i
  apply hc.isColimit.hom_ext
  intro j
  change c.entry b (b.matrix hb c hc m)† j.as i.as =
    c.entry b (c.matrix hc b hb (fun j i ↦ (m i j)†)) j.as i.as
  rw [b.dagger_entry c, b.entry_matrix hb c hc, c.entry_matrix hc b hb]

end Dagger

end Matrix

section Comparison

variable (c : Bicone F) (hc : c.IsBilimit)

section Dagger

variable [DaggerCategory C] [b.IsDagger] [c.IsDagger]

/-- The canonical comparison of two dagger biproducts is unitary. -/
theorem isUnitary_iso : IsUnitary (b.iso hb c hc).hom := by
  rw [isUnitary_hom_iff_dagger_hom_eq_inv]
  apply hc.isColimit.hom_ext
  intro i
  change c.ι i.as ≫ (b.iso hb c hc).hom† = c.ι i.as ≫ (b.iso hb c hc).inv
  calc
    c.ι i.as ≫ (b.iso hb c hc).hom†
        = ((b.iso hb c hc).hom ≫ c.π i.as)† := by
            rw [dagger_comp, IsDagger.dagger_π]
    _ = (b.π i.as)† := by rw [b.iso_hom_π hb c hc i.as]
    _ = b.ι i.as := IsDagger.dagger_π b i.as
    _ = c.ι i.as ≫ (b.iso hb c hc).inv := by
      change b.ι i.as = c.ι i.as ≫ c.desc hc b.ι
      rw [ι_desc]

end Dagger

end Comparison

end CategoryTheory.Limits.Bicone

namespace CategoryTheory.Limits.BinaryBicone

open DaggerCategory

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X Y : C} (b : BinaryBicone X Y)

section Dagger

variable [DaggerCategory C]

/-- A binary bicone whose injections are adjoint to its projections. -/
class IsDagger : Prop where
  /-- The first injection and projection are adjoints. -/
  dagger_inl : b.inl† = b.fst
  /-- The second injection and projection are adjoints. -/
  dagger_inr : b.inr† = b.snd

variable [b.IsDagger]

/-- The first projection is the dagger of the first injection. -/
@[simp]
lemma IsDagger.dagger_fst : b.fst† = b.inl := by
  simpa only [involutive_dagger] using (congrArg dagger (IsDagger.dagger_inl (b := b))).symm

/-- The second projection is the dagger of the second injection. -/
@[simp]
lemma IsDagger.dagger_snd : b.snd† = b.inr := by
  simpa only [involutive_dagger] using (congrArg dagger (IsDagger.dagger_inr (b := b))).symm

end Dagger

variable (hb : b.IsBilimit)

section Dagger

variable [DaggerCategory C] [b.IsDagger]

/-- Dagger exchanges the row and column maps of a binary dagger biproduct. -/
theorem dagger_desc {Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (b.desc hb f g)† = b.lift hb f† g† := by
  apply BinaryFan.IsLimit.hom_ext hb.isLimit
  · change (b.desc hb f g)† ≫ b.fst = b.lift hb f† g† ≫ b.fst
    rw [lift_fst, ← IsDagger.dagger_inl (b := b), ← dagger_comp, inl_desc]
  · change (b.desc hb f g)† ≫ b.snd = b.lift hb f† g† ≫ b.snd
    rw [lift_snd, ← IsDagger.dagger_inr (b := b), ← dagger_comp, inr_desc]

/-- Dagger exchanges the column and row maps of a binary dagger biproduct. -/
theorem dagger_lift {Z : C} (f : Z ⟶ X) (g : Z ⟶ Y) :
    (b.lift hb f g)† = b.desc hb f† g† := by
  have h := congrArg dagger (b.dagger_desc hb f† g†)
  simpa only [involutive_dagger] using h.symm

end Dagger

section Comparison

variable [DaggerCategory C] [b.IsDagger]

/-- The family view of a binary dagger bicone is still a dagger bicone. -/
instance toBiconeIsDagger : b.toBicone.IsDagger where
  dagger_ι i := by
    cases i with
    | left => exact IsDagger.dagger_inl (b := b)
    | right => exact IsDagger.dagger_inr (b := b)

variable (c : BinaryBicone X Y) (hc : c.IsBilimit) [c.IsDagger]

/-- The canonical comparison of two binary dagger biproducts is unitary. -/
theorem isUnitary_iso : IsUnitary (b.iso hb c hc).hom :=
  b.toBicone.isUnitary_iso ((b.toBiconeIsBilimit).symm hb) c.toBicone
    ((c.toBiconeIsBilimit).symm hc)

end Comparison

end CategoryTheory.Limits.BinaryBicone

namespace CategoryTheory.Limits.Bicone

/-- Taking the binary view of a dagger bicone preserves its dagger normalization. -/
theorem isDagger_toBinaryBicone {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [DaggerCategory C] {X Y : C} (b : Bicone (pairFunction X Y)) [b.IsDagger] :
    b.toBinaryBicone.IsDagger where
  dagger_inl := IsDagger.dagger_ι (b := b) WalkingPair.left
  dagger_inr := IsDagger.dagger_ι (b := b) WalkingPair.right

end CategoryTheory.Limits.Bicone

namespace CategoryTheory.DaggerCategory

universe u v

section Family

variable {C : Type u} [Category.{v} C] [DaggerCategory C] [HasZeroMorphisms C]

/-- A specific dagger biproduct, with its bilimit and dagger witnesses. -/
structure DaggerBiproductData {ι : Type*} (F : ι → C) where
  /-- The bicone carrying the orthogonal direct sum. -/
  bicone : Bicone F
  /-- The bicone is both a limit and a colimit. -/
  isBilimit : bicone.IsBilimit
  /-- Its injections are adjoint to its projections. -/
  isDagger : bicone.IsDagger

/-- Existence of a dagger biproduct without normalizing Mathlib's chosen biproduct. -/
class HasDaggerBiproduct {ι : Type*} (F : ι → C) : Prop where
  /-- A normalized bilimit bicone exists. -/
  exists_daggerBiproduct : Nonempty (DaggerBiproductData F)

/-- A chosen dagger biproduct, selected together with its normalization. -/
noncomputable def daggerBiproduct {ι : Type*} (F : ι → C)
    [HasDaggerBiproduct F] : DaggerBiproductData F :=
  Classical.choice HasDaggerBiproduct.exists_daggerBiproduct

/-- A dagger biproduct supplies an ordinary biproduct, without normalizing its choice. -/
instance {ι : Type*} (F : ι → C) [HasDaggerBiproduct F] : HasBiproduct F where
  exists_biproduct := ⟨⟨(daggerBiproduct F).bicone, (daggerBiproduct F).isBilimit⟩⟩

namespace DaggerBiproductData

variable {ι : Type*} {F : ι → C} (d : DaggerBiproductData F)

/-- The chosen dagger bicone carries its dagger property. -/
instance : d.bicone.IsDagger := d.isDagger

end DaggerBiproductData

end Family

section Binary

variable {C : Type u} [Category.{v} C] [DaggerCategory C] [HasZeroMorphisms C]

/-- A specific binary dagger biproduct with its bilimit and dagger witnesses. -/
structure DaggerBinaryBiproductData (X Y : C) where
  /-- The bicone carrying the orthogonal binary sum. -/
  bicone : BinaryBicone X Y
  /-- The bicone is both a limit and a colimit. -/
  isBilimit : bicone.IsBilimit
  /-- Its injections are adjoint to its projections. -/
  isDagger : bicone.IsDagger

/-- Existence of a binary dagger biproduct without normalizing the ordinary choice. -/
class HasDaggerBinaryBiproduct (X Y : C) : Prop where
  /-- A normalized binary bilimit bicone exists. -/
  exists_daggerBinaryBiproduct : Nonempty (DaggerBinaryBiproductData X Y)

/-- A chosen binary dagger biproduct together with its normalization. -/
noncomputable def daggerBinaryBiproduct (X Y : C) [HasDaggerBinaryBiproduct X Y] :
    DaggerBinaryBiproductData X Y :=
  Classical.choice HasDaggerBinaryBiproduct.exists_daggerBinaryBiproduct

/-- A binary dagger biproduct supplies an ordinary binary biproduct. -/
instance (X Y : C) [HasDaggerBinaryBiproduct X Y] : HasBinaryBiproduct X Y where
  exists_binary_biproduct :=
    ⟨⟨(daggerBinaryBiproduct X Y).bicone, (daggerBinaryBiproduct X Y).isBilimit⟩⟩

namespace DaggerBinaryBiproductData

variable {X Y : C} (d : DaggerBinaryBiproductData X Y)

/-- The chosen binary dagger bicone carries its dagger property. -/
instance : d.bicone.IsDagger := d.isDagger

end DaggerBinaryBiproductData

end Binary

section Additive

variable {C : Type u} [Category.{v} C] [DaggerCategory C] [Semiadditive C]

/-- The dagger distributes over addition given a binary dagger biproduct of the domain. -/
theorem dagger_add {X Y : C} (b : BinaryBicone X X) (hb : b.IsBilimit) [b.IsDagger]
    (f g : X ⟶ Y) : (f + g)† = f† + g† := by
  have hd : b.desc hb f g = b.fst ≫ f + b.snd ≫ g := by
    apply BinaryCofan.IsColimit.hom_ext hb.isColimit <;> simp
  have hl : b.lift hb f† g† = f† ≫ b.inl + g† ≫ b.inr := by
    apply BinaryFan.IsLimit.hom_ext hb.isLimit <;>
      simp [Category.assoc, b.inl_fst, b.inl_snd, b.inr_fst, b.inr_snd]
  have hsum : f + g = b.lift hb (𝟙 X) (𝟙 X) ≫ b.desc hb f g := by simp [hd]
  rw [hsum, dagger_comp, b.dagger_desc, b.dagger_lift, dagger_id, hl]
  simp [Category.assoc]

end Additive

end CategoryTheory.DaggerCategory
