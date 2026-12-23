/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CategoryTheory.Category.RelCat.Biproducts
public import FQFP.CategoryTheory.Category.RelCat.MonoidalDagger
public import FQFP.CategoryTheory.Monoidal.Measurement

/-!
# Relational measurement semantics

States and effects in `RelCat` are subsets, and a Born scalar is true exactly when
the state and effect subsets intersect. Complete effect families cover the object;
disjoint effect families have nonempty, pairwise disjoint blocks.

## Main definitions

* `stateEquivSet`, `effectEquivSet`: states and effects as subsets.
* `EffectSetsFormPartition`: coverage by nonempty pairwise disjoint effect subsets.

## Main results

* `isIsometry_state_iff_nonempty`: relational unit states are nonempty subsets.
* `complete_disjoint_iff_partition`: **Example 2.54**.
* `isIsometry_dagger_sum_lift_of_partition`: the disjointness theorem applied to a partition.
* `sum_probability_eq_one_of_cover`: Boolean normalization from coverage, without inverses.
-/

@[expose] public section

open scoped TauCeti.DaggerCategory

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DaggerCategory

namespace CategoryTheory.RelCat

universe u

variable {X : Type u}

/-- The subset denoted by a relational state. -/
def stateSet (a : State (C := RelCat) X) : Set X := {x | (PUnit.unit, x) ∈ a.rel}

/-- The subset denoted by a relational effect. -/
def effectSet (x : Effect (C := RelCat) X) : Set X := {a | (a, PUnit.unit) ∈ x.rel}

/-- Relational states are precisely subsets of the object. -/
def stateEquivSet : State (C := RelCat) X ≃ Set X where
  toFun := stateSet
  invFun s := .ofRel {p | p.2 ∈ s}
  left_inv a := by
    ext ⟨⟨⟩, x⟩
    rfl
  right_inv _ := rfl

/-- Relational effects are precisely subsets of the object. -/
def effectEquivSet : Effect (C := RelCat) X ≃ Set X :=
  (daggerEquiv (C := RelCat) X (𝟙_ RelCat)).trans stateEquivSet

/-- A relational scalar is the identity exactly when it contains the unique pair. -/
theorem scalar_eq_id_iff (f : 𝟙_ RelCat.{u} ⟶ 𝟙_ RelCat.{u}) :
    f = 𝟙 _ ↔ (PUnit.unit, PUnit.unit) ∈ f.rel := by
  constructor
  · rintro rfl
    rfl
  · intro h
    ext ⟨⟨⟩, ⟨⟩⟩
    exact iff_of_true h rfl

/-- An isometric relational state is exactly a nonempty subset. -/
theorem isIsometry_state_iff_nonempty (a : State (C := RelCat) X) :
    IsIsometry a ↔ ∃ z : X, z ∈ stateSet a := by
  refine (isIsometry_iff a).trans ((scalar_eq_id_iff _).trans ?_)
  change (∃ z, z ∈ stateSet a ∧ z ∈ stateSet a) ↔ _
  simp only [and_self]

/-- A relational Born scalar holds exactly when the state meets the effect. -/
theorem probability_nonempty_intersection (a : State (C := RelCat) X) (x : Effect (C := RelCat) X) :
    (PUnit.unit, PUnit.unit) ∈ (probability a x).asHom.rel ↔
      ∃ z : X, z ∈ stateSet a ∧ z ∈ effectSet x := by
  constructor
  · rintro ⟨z, hz, ⟨⟩, hx, _⟩
    exact ⟨z, hz, hx⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨z, hz, PUnit.unit, hx, z, hx, hz⟩

/-- A family of relational effects is complete exactly when its subsets cover the object. -/
theorem complete_iff_cover {ι : Type*} (x : ι → Effect (C := RelCat) X) :
    Effect.Complete x ↔ ∀ z : X, ∃ i : ι, z ∈ effectSet (x i) := by
  constructor
  · intro hc z
    by_contra hn
    let a : State (C := RelCat) X := stateEquivSet.symm {z}
    refine (Hom.eq_zero_iff a).mp (hc a ?_) PUnit.unit z rfl
    intro i
    apply (Hom.comp_eq_zero_iff a (x i)).mpr
    rintro ⟨⟩ w ⟨⟩ hw hi
    change w = z at hw
    exact hn ⟨i, hw ▸ hi⟩
  · intro hcover Y f hf
    apply (Hom.eq_zero_iff f).mpr
    intro y z hyz
    obtain ⟨i, hi⟩ := hcover z
    exact (Hom.comp_eq_zero_iff f (x i)).mp (hf i) hyz hi

/-- A dagger-effect composite is true exactly when the two effect subsets meet. -/
theorem effect_dagger_comp_effect_iff (x y : Effect (C := RelCat) X) :
    (PUnit.unit, PUnit.unit) ∈ (x† ≫ y).rel ↔
      ∃ z : X, z ∈ effectSet x ∧ z ∈ effectSet y := Iff.rfl

/-- The relational dagger composite is identity exactly for a nonempty effect subset. -/
theorem effect_dagger_comp_self_eq_id_iff (x : Effect (C := RelCat) X) :
    x† ≫ x = 𝟙 (𝟙_ RelCat.{u}) ↔ ∃ z : X, z ∈ effectSet x :=
  (isIsometry_iff x†).symm.trans (isIsometry_state_iff_nonempty x†)

/-- The relational dagger composite is zero exactly for disjoint effect subsets. -/
theorem effect_dagger_comp_effect_eq_zero_iff (x y : Effect (C := RelCat) X) :
    x† ≫ y = 0 ↔ ∀ z : X, ¬ (z ∈ effectSet x ∧ z ∈ effectSet y) := by
  refine (Hom.comp_eq_zero_iff x† y).trans ?_
  exact ⟨fun h _ hz ↦ h hz.1 hz.2, fun h ⟨⟩ z ⟨⟩ hx hy ↦ h z ⟨hx, hy⟩⟩

/-- Relational disjointness means nonempty, pairwise disjoint effect subsets. -/
theorem disjoint_iff_nonempty_pairwise {ι : Type*} (x : ι → Effect (C := RelCat) X) :
    Effect.Disjoint x ↔
      (∀ i, ∃ z : X, z ∈ effectSet (x i)) ∧
      _root_.Pairwise (fun i j ↦ ∀ z : X,
        ¬ (z ∈ effectSet (x i) ∧ z ∈ effectSet (x j))) := by
  simp only [Effect.Disjoint, effect_dagger_comp_self_eq_id_iff, _root_.Pairwise,
    effect_dagger_comp_effect_eq_zero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h _ _ hij ↦ h hij.symm, fun h _ _ hij ↦ h hij.symm⟩

/-- The three set-theoretic conditions defining a partition of the effect subsets. -/
def EffectSetsFormPartition {ι : Type*} (x : ι → Effect (C := RelCat) X) : Prop :=
  (∀ z : X, ∃ i : ι, z ∈ effectSet (x i)) ∧
  (∀ i, ∃ z : X, z ∈ effectSet (x i)) ∧
  _root_.Pairwise (fun i j ↦ ∀ z : X,
    ¬ (z ∈ effectSet (x i) ∧ z ∈ effectSet (x j)))

/-- The fibers of a surjective outcome map form a partition into nonempty effect sets. -/
theorem EffectSetsFormPartition.of_surjective {ι : Type*} {x : ι → Effect (C := RelCat) X}
    (f : X → ι) (hf : Function.Surjective f)
    (h : ∀ z i, z ∈ effectSet (x i) ↔ f z = i) : EffectSetsFormPartition x := by
  refine ⟨fun z ↦ ⟨f z, (h z _).mpr rfl⟩, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := hf i
    exact ⟨z, (h z i).mpr hz⟩
  · intro i j hij z hz
    exact hij (((h z i).mp hz.1).symm.trans ((h z j).mp hz.2))

/-- Example 2.54: complete, disjoint effects are exactly relational partitions. -/
theorem complete_disjoint_iff_partition {ι : Type*} (x : ι → Effect (C := RelCat) X) :
    Effect.Complete x ∧ Effect.Disjoint x ↔ EffectSetsFormPartition x :=
  and_congr (complete_iff_cover x) (disjoint_iff_nonempty_pairwise x)

/-- A partition's relational measurement lift has an isometric dagger.
This uses the explicit disjoint-union witness and needs no additive inverses. -/
theorem isIsometry_dagger_sum_lift_of_partition {ι : Type*} [Small.{u} ι]
    (x : ι → Effect (C := RelCat) X) (hx : EffectSetsFormPartition x) :
    IsIsometry ((sumBicone (fun _ : ι ↦ 𝟙_ RelCat.{u})).lift
      (sumBiconeIsBilimit _) x)† :=
  (Effect.disjoint_iff_isIsometry_dagger_lift
    (sumBicone (fun _ : ι ↦ 𝟙_ RelCat.{u})) (sumBiconeIsBilimit _) x).1
      ((complete_disjoint_iff_partition x).2 hx).2

/-- Boolean normalization for finite relational measurements, using coverage directly. -/
theorem sum_probability_eq_one_of_cover {ι : Type*} [Fintype ι]
    (x : ι → Effect (C := RelCat) X) (hx : Effect.Complete x)
    (a : State (C := RelCat) X) [IsIsometry a] : ∑ i, probability a (x i) = 1 := by
  apply End.ext
  rw [Semiadditive.end_sum_asHom]
  apply (scalar_eq_id_iff _).mpr
  apply (mem_rel_sum _ _ _ _).mpr
  obtain ⟨z, hz⟩ := (isIsometry_state_iff_nonempty a).mp inferInstance
  obtain ⟨i, hi⟩ := (complete_iff_cover x).mp hx z
  exact ⟨i, Finset.mem_univ i, (probability_nonempty_intersection a (x i)).mpr ⟨z, hz, hi⟩⟩

end CategoryTheory.RelCat
