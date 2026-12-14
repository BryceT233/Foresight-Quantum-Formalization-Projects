/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CategoryTheory.Limits.Shapes.Biproducts
public import FQFP.CategoryTheory.Semiadditive.Basic
public import Mathlib.CategoryTheory.Preadditive.OfBiproducts

/-!
# Semiadditive categories and biproducts

Biproducts determine addition, and finite bilimit bicones resolve the identity.

## Main results

* `Semiadditive.ofHasBinaryBiproducts`: the explicit superposition construction.
* `Semiadditive.add_eq_lift_id_desc`: addition via a binary biproduct.
* `Limits.Bicone.lift_desc`, `Limits.BinaryBicone.lift_desc`: composition through a biproduct.
* `Limits.Bicone.total`: the finite identity resolution.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe u v

namespace Semiadditive

variable {C : Type u} [Category.{v} C]

/-- Binary biproducts determine a superposition rule. This explicit construction uses Mathlib's
commutative-monoid addition; it does not replace any existing addition by instance search. -/
@[instance_reducible]
noncomputable def ofHasBinaryBiproducts [HasZeroMorphisms C] [HasBinaryBiproducts C] :
    Semiadditive C where
  homMonoid := SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts
  add_comp _ _ _ f g h := SemiadditiveOfBinaryBiproducts.add_comp f g h
  comp_add _ _ _ f g h := SemiadditiveOfBinaryBiproducts.comp_add f g h
  zero_comp _ _ _ f := Limits.zero_comp (f := f)
  comp_zero _ _ _ f := Limits.comp_zero (f := f)

variable [Semiadditive C]

/-- A binary biproduct's row map is the sum of its two components. -/
lemma desc_eq_add {X Y Z : C} [HasBinaryBiproduct X Y] (f : X ⟶ Z) (g : Y ⟶ Z) :
    biprod.desc f g = biprod.fst ≫ f + biprod.snd ≫ g := by
  ext <;> simp

/-- A binary biproduct's column map is the sum of its two components. -/
lemma lift_eq_add {X Y Z : C} [HasBinaryBiproduct X Y] (f : Z ⟶ X) (g : Z ⟶ Y) :
    biprod.lift f g = f ≫ biprod.inl + g ≫ biprod.inr := by
  ext <;> simp

/-- Addition is the diagonal followed by the row map of a binary biproduct. -/
lemma add_eq_lift_id_desc {X Y : C} [HasBinaryBiproduct X X] (f g : X ⟶ Y) :
    f + g = biprod.lift (𝟙 X) (𝟙 X) ≫ biprod.desc f g := by
  simp [desc_eq_add]

/-- Addition is the column map followed by the codiagonal of a binary biproduct. -/
lemma add_eq_lift_desc_id {X Y : C} [HasBinaryBiproduct Y Y] (f g : X ⟶ Y) :
    f + g = biprod.lift f g ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by
  simp [lift_eq_add, Category.assoc]

end Semiadditive

namespace Limits.Bicone

variable {C : Type u} [Category.{v} C] [Semiadditive C]
  {ι : Type*} [Fintype ι] {F : ι → C} (b : Bicone F)

/-- A column into a finite bilimit bicone is the sum of its components with the injections. -/
theorem lift_eq_sum (hb : b.IsBilimit) {X : C} (f : ∀ i, X ⟶ F i) :
    b.lift hb f = ∑ i, f i ≫ b.ι i := by
  apply hb.isLimit.hom_ext
  rintro ⟨j⟩
  exact (b.lift_π hb f j).trans (Semiadditive.sum_comp_retraction f b.ι j (b.π j)
    (bicone_ι_π_self b j) (fun _ hij ↦ bicone_ι_π_ne b hij)).symm

/-- Composing a column with a row sums the componentwise composites. -/
theorem lift_desc (hb : b.IsBilimit) {X Y : C} (f : ∀ i, X ⟶ F i) (g : ∀ i, F i ⟶ Y) :
    b.lift hb f ≫ b.desc hb g = ∑ i, f i ≫ g i := by
  simp only [b.lift_eq_sum hb, Semiadditive.sum_comp, Category.assoc, ι_desc]

/-- The coordinate projections and injections of a finite bilimit resolve its identity. -/
theorem total (hb : b.IsBilimit) : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt := by
  rw [← b.lift_eq_sum hb]
  apply hb.isLimit.hom_ext
  exact fun i ↦ (b.lift_π hb b.π i.as).trans (Category.id_comp _).symm

end Limits.Bicone

namespace Limits.BinaryBicone

variable {C : Type u} [Category.{v} C] [Semiadditive C] {X Y : C}

/-- Composing a binary column with a row adds the two componentwise composites. -/
theorem lift_desc (b : BinaryBicone X Y) (hb : b.IsBilimit) {T U : C}
    (f : T ⟶ X) (g : T ⟶ Y) (h : X ⟶ U) (k : Y ⟶ U) :
    b.lift hb f g ≫ b.desc hb h k = f ≫ h + g ≫ k := by
  have hd : b.desc hb h k = b.fst ≫ h + b.snd ≫ k := by
    apply BinaryCofan.IsColimit.hom_ext hb.isColimit <;> simp
  simp [hd]

end Limits.BinaryBicone

end CategoryTheory
