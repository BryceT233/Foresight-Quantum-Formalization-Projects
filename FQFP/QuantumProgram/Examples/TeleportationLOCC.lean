/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Teleportation
public import FQFP.CQM.Qudit.ResourceTheory.LOCCComposition
public import FQFP.CQM.Qudit.State.TensorPower
import FQFP.CQM.Qudit.Channel.Process.Tomography

/-!
# Teleportation by local operations and classical communication

Alice holds the input and her half of a shared Bell pair. Her Bell measurement leaves
the tensor unit on her side and sends one of four labels to Bob. The shared pair is
part of the initial state, outside the local protocol.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory Qudit

namespace QuantumProgram

/-- Alice's destructive Bell measurement has no access to Bob's wire. -/
def localBellMeasurement : Instrument (Qubit ⊗ Qubit) (𝟙_ Qudit) (Fin 4) :=
  .ofOperators (fun i => (qubitBellEffects i).hom) (by
    simpa only [hom_sum, hom_comp, hom_dagger, hom_id] using!
      congrArg Hom.hom sum_qubitBellEffects_comp_dagger)

private lemma setup_map (ρ : Density Qubit) :
    ρ.map (attachTeleportationResource Qubit bellState) =
      (ρ.tensor bellDensity).map (α_ Qubit Qubit Qubit).inv := by
  have he : Density.tensorUnit.map bellState = bellDensity := by
    rw [Density.tensorUnit, Density.map_pure]
    apply Density.ext
    rw [bellDensity_op_eq_outer_bellState]
    rfl
  unfold attachTeleportationResource
  rw [Density.map_comp, Density.map_comp, ← ρ.tensorCopies_one_eq_map]
  change ((ρ.tensor Density.tensorUnit).map _).map _ = _
  rw [Density.map_tensor, Density.map_id, he]

private lemma tensorUnit_map {H : Qudit} (ρ : Density H) :
    (Density.tensorUnit.tensor ρ).map (λ_ H).hom = ρ := by
  apply Density.ext
  change Superoperator.conjugate (λ_ H).hom.hom
    (Operator.tensor Density.tensorUnit.op ρ.op) = _
  rw [hom_hom_leftUnitor, ← TensorProduct.toLinearEquiv_lidIsometry, Density.op_tensorUnit]
  exact (DFunLike.congr_fun (Superoperator.relabel_eq_conjugate _).symm _).trans
    (by simp [Superoperator.relabel_lid_tensor])

/-- The corrected local instrument before discarding the classical label. -/
def localTeleportationInstrument :
    Instrument ((Qubit ⊗ Qubit) ⊗ Qubit) ((𝟙_ Qudit) ⊗ Qubit) (Fin 4) :=
  (localBellMeasurement.tensorRight (QuantumChannel.id Qubit)).postprocess fun i =>
    (QuantumChannel.id (𝟙_ Qudit)).tensor (QuantumChannel.ofIsometry (corrections i))

/-- The corrected local branch with its shared resource is the original teleportation
branch, with the empty output on Alice's side made explicit. -/
theorem localTeleportationInstrument_branch (i : Fin 4) :
    localTeleportationInstrument.branch i ∘ₗ
      Superoperator.conjugate (attachTeleportationResource Qubit bellState).hom =
      Superoperator.conjugate (λ_ Qubit).inv.hom ∘ₗ teleportationInstrument.branch i := by
  have hm : (localBellMeasurement.tensorRight (QuantumChannel.id Qubit)).branch i =
      Superoperator.conjugate (qubitBellEffects i ▷ Qubit).hom := by
    rw [hom_whiskerRight, Superoperator.conjugate_tensor, Superoperator.conjugate_id]
    rfl
  have hc : ((QuantumChannel.id (𝟙_ Qudit)).tensor
      (QuantumChannel.ofIsometry (corrections i))).toSuperoperator =
      Superoperator.conjugate ((𝟙_ Qudit) ◁ corrections i).hom := by
    rw [hom_whiskerLeft, Superoperator.conjugate_tensor, Superoperator.conjugate_id]
    rfl
  have he : attachTeleportationResource Qubit bellState ≫
      (qubitBellEffects i ▷ Qubit) ≫ ((𝟙_ Qudit) ◁ corrections i) =
      teleportationBranch bellState (qubitBellEffects i) (corrections i) ≫ (λ_ Qubit).inv := by
    rw [teleportationBranch, Category.assoc, Category.assoc, Category.assoc,
      leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  rw [teleportationInstrument_branch, teleportationBranchMap, teleportationKraus,
    ← Superoperator.conjugate_comp, ← hom_comp, ← he]
  change (((QuantumChannel.id (𝟙_ Qudit)).tensor
    (QuantumChannel.ofIsometry (corrections i))).toSuperoperator ∘ₗ
    (localBellMeasurement.tensorRight (QuantumChannel.id Qubit)).branch i) ∘ₗ _ = _
  rw [hm, hc, hom_comp, hom_comp, Superoperator.conjugate_comp, Superoperator.conjugate_comp]

/-- Every input, including a mixed one, gives each Bell label with probability one quarter. -/
theorem probability_teleportationLOCC (ρ : Density Qubit) (i : Fin 4) :
    (localBellMeasurement.tensorRight (QuantumChannel.id Qubit)).probability
      ((ρ.tensor bellDensity).map (α_ Qubit Qubit Qubit).inv) i = 1 / 4 := by
  rw [← setup_map, ← Instrument.probability_postprocess _
    (fun j => (QuantumChannel.id (𝟙_ Qudit)).tensor (QuantumChannel.ofIsometry (corrections j)))]
  change (localTeleportationInstrument.branch i
    (Superoperator.conjugate (attachTeleportationResource Qubit bellState).hom ρ.op)).trace.re =
      1 / 4
  rw [← LinearMap.comp_apply, localTeleportationInstrument_branch, LinearMap.comp_apply]
  exact (congrArg Complex.re ((QuantumChannel.ofIsometry (λ_ Qubit).inv).tracePreserving
    (teleportationInstrument.branch i ρ.op))).trans (probability_teleportationInstrument ρ i)

/-- Alice sends the Bell label, Bob responds by a local unitary, and both stop. -/
def teleportationLOCC : LOCCProtocol (Qubit ⊗ Qubit) Qubit (𝟙_ Qudit) Qubit :=
  .oneWay localBellMeasurement corrections

/-- Discarding the label in the local instrument realizes the protocol channel. -/
theorem teleportationLOCC_toChannel :
    teleportationLOCC.toChannel = localTeleportationInstrument.toChannel :=
  LOCCProtocol.toChannel_oneWay localBellMeasurement corrections

/-- On every possible transcript Bob receives the original input, including mixed states. -/
theorem teleportationLOCC_transforms (ρ : Density Qubit) :
    teleportationLOCC.Transforms ((ρ.tensor bellDensity).map (α_ Qubit Qubit Qubit).inv)
      (Density.tensorUnit.tensor ρ) := by
  have hu : ρ.map (λ_ Qubit).inv = Density.tensorUnit.tensor ρ :=
    (congrArg (fun σ => σ.map (λ_ Qubit).inv) (tensorUnit_map ρ).symm).trans
      (Density.map_hom_inv (λ_ Qubit) _)
  rw [← setup_map, ← hu, teleportationLOCC, LOCCProtocol.oneWay_transforms_iff]
  intro i hi
  rw [← Instrument.conditional_postprocess _ (fun j => (QuantumChannel.id (𝟙_ Qudit)).tensor
    (QuantumChannel.ofIsometry (corrections j))) _ _ hi]
  apply localTeleportationInstrument.conditional_eq_of_branch_eq_smul _ _ _ (a := 1 / 4)
  change localTeleportationInstrument.branch i
    (Superoperator.conjugate (attachTeleportationResource Qubit bellState).hom ρ.op) =
      _ • Superoperator.conjugate (λ_ Qubit).inv.hom ρ.op
  rw [← LinearMap.comp_apply, localTeleportationInstrument_branch, LinearMap.comp_apply,
    teleportationInstrument_branch, teleportationBranchMap_apply, map_smul]

/-- Both implementations give the same quantum channel after the transcript is forgotten.
The unitor removes Alice's empty local system at the output. -/
theorem teleportationLOCC_eq_program :
    (QuantumChannel.ofIsometry (λ_ Qubit).hom).comp
      (teleportationLOCC.toChannel.comp
        (QuantumChannel.ofIsometry (attachTeleportationResource Qubit bellState))) =
      (QuantumChannel.partialTraceRight Qubit (std 4)).comp
        teleportationProgram.recordedChannel := by
  rw [teleportationProgram_forget_record]
  apply QuantumChannel.ext_map_pure
  intro v
  rw [QuantumChannel.map_comp, QuantumChannel.map_comp, QuantumChannel.map_ofIsometry,
    QuantumChannel.map_ofIsometry, setup_map, (teleportationLOCC_transforms _).map_eq,
    tensorUnit_map, teleportationChannel_map]

/-- With the Bell pair supplied in advance, the local protocol also transmits a qubit
entangled with an untouched reference, preserving their entire joint state. -/
theorem teleportationLOCC_tensor_map (R : Qudit) (ρ : Density (Qubit ⊗ R)) :
    let Φ := (QuantumChannel.ofIsometry (λ_ Qubit).hom).comp
      (teleportationLOCC.toChannel.comp
        (QuantumChannel.ofIsometry (attachTeleportationResource Qubit bellState)))
    (Φ.tensor (QuantumChannel.id R)).map ρ = ρ := by
  dsimp only
  rw [teleportationLOCC_eq_program, teleportationProgram_forget_record,
    teleportationChannel_tensor_map]

end QuantumProgram
