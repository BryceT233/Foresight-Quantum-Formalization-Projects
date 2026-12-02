/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# States and effects in a monoidal category

States are arrows from the tensor unit and effects are arrows into it.
The monoidal structure also defines products of independent states.

## Main definitions

* `MonoidalCategory.State`, `MonoidalCategory.JointState`: states and joint states.
* `MonoidalCategory.State.tensor`: the joint state prepared by two independent states.
* `MonoidalCategory.JointState.IsProduct`: a joint state prepared by two independent states.
* `MonoidalCategory.Effect`: an arrow to the tensor unit.

## Main results

* `MonoidalCategory.State.isProduct_tensor`: tensoring two states gives a product state.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

section States

/-- A state of an object `c` is a morphism from the monoidal unit `𝟙_ C` into `c`. -/
abbrev State (c : C) : Type _ := 𝟙_ C ⟶ c

/-- A joint state of two objects `c₁` and `c₂` is a morphism from the monoidal unit `𝟙_ C`
into their tensor product `c₁ ⊗ c₂`. -/
abbrev JointState (c₁ c₂ : C) : Type _ := 𝟙_ C ⟶ c₁ ⊗ c₂

/-- The product state prepared by two independent states (§1.1.3). -/
def State.tensor {X Y : C} (a : State X) (b : State Y) : JointState X Y :=
  (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)

/-- Applying a local process to each output of a product state. -/
lemma State.tensor_comp {X Y X' Y' : C} (a : State X) (b : State Y)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    a.tensor b ≫ (f ⊗ₘ g) = State.tensor (a ≫ f) (b ≫ g) := by
  simp only [State.tensor, Category.assoc, tensorHom_comp_tensorHom]

/-- A joint state is a product if it can be prepared from two independent states. -/
def JointState.IsProduct {X Y : C} (f : JointState X Y) : Prop :=
  ∃ (a : State X) (b : State Y), f = a.tensor b

/-- Tensoring two states gives a product state. -/
theorem State.isProduct_tensor {X Y : C} (a : State X) (b : State Y) :
    (a.tensor b).IsProduct :=
  ⟨a, b, rfl⟩

end States

/-- An effect on an object `c` is a morphism from `c` into the monoidal unit `𝟙_ C`. -/
abbrev Effect (c : C) : Type _ := c ⟶ 𝟙_ C

end CategoryTheory.MonoidalCategory
