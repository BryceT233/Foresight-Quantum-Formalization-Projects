/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bingyu Xia
-/
module

public import FQFP.CQM.Category.Teleportation
public import FQFP.CategoryTheory.Category.RelCat.Measurement
public import FQFP.CategoryTheory.Category.RelCat.Rigid
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Tactic.FinCases

/-!
# Relational teleportation: one-time-pad correctness

`FQFP.CQM.Category.Teleportation` proves that each unitary branch of the teleportation protocol
recovers its input. In `RelCat`, the pairing is the self-dual diagonal pairing
`exactPairingSelf`, and the unitary corrections are bijections.

On the two-element set `RelCat.bit`, the corrections are identity and boolean negation.
Both corrected branches are the identity relation, giving the input-output correctness of
the one-time pad in Example 3.18. The corresponding Bell effects form a complete disjoint
family (`bitBellEffects_complete`, `bitBellEffects_disjoint`), hence a measurement in the sense
of Definition 2.51. Both outcomes are possible for every input. The semantics is relational
and supplies no probability distribution for a Shannon-theoretic secrecy claim.

## Main definitions

* `RelCat.bit`: the two-element set as an object of `RelCat`.
* `RelCat.boolNot`: boolean negation, as a unitary endomorphism of `bit`.
* `RelCat.bellEffect`: the Bell effect `U† ▷ X ≫ ε` of a correction `U`.
* `RelCat.bitBellEffects`: the two Bell effects of the one-time-pad corrections.

## Main results

* `RelCat.correctedTeleportation_id`, `RelCat.correctedTeleportation_not`: the two one-time-pad
  branches recover the input.
* `RelCat.bitBellEffects_complete`, `RelCat.bitBellEffects_disjoint`: the two Bell effects form a
  complete, disjoint family.
* `RelCat.mem_bellEffect`: the Bell effect of `U` is the graph of `U`, read as
  `((a, b), ()) ∈ rel ↔ (b, a) ∈ U.rel`.
* `RelCat.mem_bitBellEffects_iff`: the two-bit Bell measurement reads the XOR of its inputs.
-/

@[expose] public section

open scoped TauCeti.DaggerCategory

universe u

open CategoryTheory MonoidalCategory DaggerCategory

namespace CategoryTheory.RelCat

/-- The two-element set, as an object of `RelCat`. -/
def bit : RelCat.{0} := Bool

variable {X : RelCat.{u}}

/-- The Bell effect of a correction `U`: the effect of the branch whose correction is `U`. -/
def bellEffect (U : X ⟶ X) : Effect (X ⊗ X) := (U† ▷ X) ≫ ε_ X X

/-- The Bell effect of `U` relates `(a, b)` to the unit exactly when `(b, a)` is in `U`. -/
lemma mem_bellEffect (U : X ⟶ X) (a b : X) :
    ((a, b), (PUnit.unit : 𝟙_ RelCat.{u})) ∈ (bellEffect U).rel ↔ (b, a) ∈ U.rel := by
  change (∃ p : X × X, ((p.1, a) ∈ U.rel ∧ b = p.2) ∧ p.1 = p.2) ↔ _
  constructor
  · rintro ⟨⟨c, d⟩, ⟨hc, hb⟩, hcd⟩
    exact hcd.trans hb.symm ▸ hc
  · exact fun h ↦ ⟨(b, b), ⟨h, rfl⟩, rfl⟩

/-- The effect set of the Bell effect of `U`: it consists of the pairs `(a, b)` with `(b, a)` in
the relation `U`. -/
lemma effectSet_bellEffect (U : X ⟶ X) (a b : X) :
    (a, b) ∈ effectSet (bellEffect U) ↔ (b, a) ∈ U.rel :=
  mem_bellEffect U a b

/-- The one-time-pad correction: boolean negation, as a unitary endomorphism of the two-element
set. -/
def boolNot : bit ⟶ bit :=
  (graphFunctor.mapIso (Equiv.boolNot).toIso).hom

/-- Boolean negation is unitary, so it is an admissible correction. -/
instance : IsUnitary boolNot :=
  isUnitary_graphFunctor_mapIso (Equiv.boolNot).toIso

/-- The relation underlying boolean negation is the graph of `not`. -/
lemma mem_boolNot_rel (a b : bit) : (a, b) ∈ boolNot.rel ↔ (!a) = b := by
  simp only [boolNot, Functor.mapIso_hom]
  exact Function.mem_graph_iff (fun x : Bool => (!x)) (a, b)

/-- The identity relation, read on a pair. -/
lemma mem_id_rel (a b : bit) : (a, b) ∈ ((𝟙 bit : bit ⟶ bit)).rel ↔ a = b :=
  SetRel.mem_id

/-- The two Bell effects of the one-time-pad corrections. -/
def bitBellEffects : Fin 2 → Effect (bit ⊗ bit) :=
  Fin.cases (bellEffect (𝟙 bit)) fun _ => bellEffect boolNot

@[simp]
lemma bitBellEffects_zero : bitBellEffects 0 = bellEffect (𝟙 bit) := rfl

@[simp]
lemma bitBellEffects_one : bitBellEffects 1 = bellEffect boolNot := rfl

/-- The Bell outcome is the XOR of the two bits, with `false` labeling the identity branch. -/
lemma mem_bitBellEffects_iff (a b : bit) (i : Fin 2) :
    (a, b) ∈ effectSet (bitBellEffects i) ↔ finTwoEquiv.symm (Bool.xor a b) = i := by
  have h : ∀ x y : Bool, (y = x ↔ finTwoEquiv.symm (Bool.xor x y) = 0) ∧
      ((!y) = x ↔ finTwoEquiv.symm (Bool.xor x y) = 1) := by decide
  fin_cases i
  · exact (effectSet_bellEffect (𝟙 bit) a b).trans ((mem_id_rel b a).trans (h a b).1)
  · exact (effectSet_bellEffect boolNot a b).trans ((mem_boolNot_rel b a).trans (h a b).2)

/-- The two Bell effects are the fibers of the surjective XOR map. -/
theorem bitBellEffects_partition : EffectSetsFormPartition bitBellEffects := by
  refine EffectSetsFormPartition.of_surjective
    (fun p ↦ finTwoEquiv.symm (Bool.xor p.1 p.2)) ?_ (fun p i ↦ mem_bitBellEffects_iff p.1 p.2 i)
  exact fun i ↦ ⟨(false, finTwoEquiv i), by simp⟩

/-- Every pair of bits lies in at least one of the two effect sets. -/
theorem bitBellEffects_complete : Effect.Complete bitBellEffects :=
  ((complete_disjoint_iff_partition _).mpr bitBellEffects_partition).1

/-- The two one-time-pad Bell effects are normalized and pairwise orthogonal. -/
theorem bitBellEffects_disjoint : Effect.Disjoint bitBellEffects :=
  ((complete_disjoint_iff_partition _).mpr bitBellEffects_partition).2

/-- The first one-time-pad branch (no correction) recovers the input. -/
theorem correctedTeleportation_id :
    correctedTeleportation bit bit (𝟙 bit) = 𝟙 bit :=
  correctedTeleportation_eq_id ..

/-- The second one-time-pad branch (negation correction) recovers the input. -/
theorem correctedTeleportation_not :
    correctedTeleportation bit bit boolNot = 𝟙 bit :=
  correctedTeleportation_eq_id ..

end CategoryTheory.RelCat
