/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Process.Environment
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The causal category of quantum channels

The arrows are exactly the existing `QuantumChannel` structures. The faithful inclusion
in `CPQudit` identifies them with causal CP processes. This category is symmetric
monoidal, but has no dagger instance: the adjoint of a TP map is unital, not generally TP.

## Main definitions and results

* `Qudit.CausalQudit`: the category with quantum channels as morphisms.
* `Qudit.CausalQudit.inclusion`: the faithful inclusion into completely positive processes.
* `Qudit.CausalQudit.discard`: discarding as a deterministic process.
* `Qudit.CausalQudit.eq_discard`: discarding is the unique deterministic effect.
-/

@[expose] public section

open scoped TauCeti.DaggerCategory

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

/-- A quantum system in the category of deterministic (CPTP) processes. -/
structure CausalQudit where
  /-- The underlying Hilbert space. -/
  toQudit : Qudit

namespace CausalQudit

noncomputable section

instance : Category CausalQudit where
  Hom H K := QuantumChannel H.toQudit K.toQudit
  id H := QuantumChannel.id H.toQudit
  comp f g := g.comp f
  id_comp f := f.comp_id
  comp_id f := f.id_comp
  assoc f g h := (QuantumChannel.comp_assoc h g f).symm

/-- Include a channel as a general CP process. -/
def inclusion : CausalQudit ⥤ CPQudit where
  obj H := ⟨H.toQudit⟩
  map f := f.toCPMap

instance : inclusion.Faithful where
  map_injective h := QuantumChannel.asCPHom_injective h

/-- Every included channel is causal. -/
lemma isCausal_inclusion {H K : CausalQudit} (f : H ⟶ K) :
    CPQudit.IsCausal (inclusion.map f) :=
  (CPQudit.isCausal_iff _).mpr f.tracePreserving

/-- Channels are precisely the causal arrows of the CP category. -/
def homEquiv (H K : CausalQudit) :
    (H ⟶ K) ≃ {f : inclusion.obj H ⟶ inclusion.obj K // CPQudit.IsCausal f} where
  toFun f := ⟨inclusion.map f, isCausal_inclusion f⟩
  invFun f := ⟨f.val, (CPQudit.isCausal_iff _).mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A unitary pure process gives an invertible deterministic process. -/
def unitaryIso {H K : Qudit} (f : H ⟶ K) [IsUnitary f] :
    (⟨H⟩ : CausalQudit) ≅ ⟨K⟩ :=
  let e := CPQudit.pure.mapIso { hom := f, inv := f† }
  { hom := QuantumChannel.ofIsometry f
    inv := QuantumChannel.ofIsometry f†
    hom_inv_id := inclusion.map_injective e.hom_inv_id
    inv_hom_id := inclusion.map_injective e.inv_hom_id }

instance : MonoidalCategoryStruct CausalQudit where
  tensorObj H K := ⟨H.toQudit ⊗ K.toQudit⟩
  tensorUnit := ⟨𝟙_ Qudit⟩
  tensorHom f g := f.tensor g
  whiskerLeft H _ _ f := (QuantumChannel.id H.toQudit).tensor f
  whiskerRight f H := f.tensor (QuantumChannel.id H.toQudit)
  associator H K L := unitaryIso (α_ H.toQudit K.toQudit L.toQudit).hom
  leftUnitor H := unitaryIso (λ_ H.toQudit).hom
  rightUnitor H := unitaryIso (ρ_ H.toQudit).hom

/-- The inclusion preserves tensor products and the unit on the nose. -/
def inclusionMonoidalData : Monoidal.InducingFunctorData inclusion where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  associator_eq _ _ _ := by
    dsimp [inclusion]
    apply CPQudit.hom_ext
    simp [-tensorHom_id, -id_tensorHom, Superoperator.tensor_id_id]
    rfl
  leftUnitor_eq _ := by
    dsimp [inclusion]
    apply CPQudit.hom_ext
    simp [-tensorHom_id, -id_tensorHom, Superoperator.tensor_id_id]
  rightUnitor_eq _ := by
    dsimp [inclusion]
    apply CPQudit.hom_ext
    simp [-tensorHom_id, -id_tensorHom, Superoperator.tensor_id_id]

instance : MonoidalCategory CausalQudit := Monoidal.induced inclusion inclusionMonoidalData

instance : inclusion.Monoidal := Monoidal.fromInducedMonoidal inclusion inclusionMonoidalData

open Functor.LaxMonoidal in
/-- The swap of deterministic processes agrees with the swap of CP processes. -/
lemma inclusion_braiding (H K : CausalQudit) :
    μ inclusion H K ≫ inclusion.map (unitaryIso (β_ H.toQudit K.toQudit).hom).hom =
      (β_ (inclusion.obj H) (inclusion.obj K)).hom ≫ μ inclusion K H :=
  (Category.id_comp (β_ (inclusion.obj H) (inclusion.obj K)).hom).trans (Category.comp_id _).symm

instance : BraidedCategory CausalQudit :=
  BraidedCategory.ofFaithful inclusion
    (fun H K => unitaryIso (β_ H.toQudit K.toQudit).hom) inclusion_braiding

instance : inclusion.Braided where
  braided := inclusion_braiding

instance : SymmetricCategory CausalQudit := SymmetricCategory.ofFaithful inclusion

/-- Discarding, now regarded as a deterministic process. -/
def discard (H : CausalQudit) : H ⟶ 𝟙_ CausalQudit :=
  ⟨CPQudit.discard ⟨H.toQudit⟩, Superoperator.isTracePreserving_discard H.toQudit⟩

/-- There is a unique deterministic effect: discarding. -/
lemma eq_discard {H : CausalQudit} (f : H ⟶ 𝟙_ CausalQudit) : f = discard H := by
  apply inclusion.map_injective
  exact (CPQudit.discarding.isCausal_effect_iff _).mp (isCausal_inclusion f)

/-- The tensor unit is terminal among deterministic processes. Its projections discard
the other subsystem. -/
instance : SemiCartesianMonoidalCategory CausalQudit where
  isTerminalTensorUnit := Limits.IsTerminal.ofUniqueHom discard fun _ f => eq_discard f
  fst H K := H ◁ discard K ≫ (ρ_ H).hom
  snd H K := discard H ▷ K ≫ (λ_ K).hom

end

end CausalQudit

/-- Regard a bundled channel as a morphism with explicit objects in the causal category. -/
abbrev QuantumChannel.asHom {H K : Qudit} (Φ : QuantumChannel H K) :
    (⟨H⟩ : CausalQudit) ⟶ ⟨K⟩ := Φ

end Qudit
