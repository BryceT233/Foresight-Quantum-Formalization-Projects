/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.TeleportationLOCC
public import FQFP.CQM.Qudit.ResourceTheory.LOCCTranscript

/-!
# Teleportation with its classical transcript

The local protocol and the feed-forward program agree as channels with both quantum
and classical output. They implement the same instrument before any labels are erased.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory Qudit

namespace QuantumProgram

/-- Identify a complete transcript with Alice's Bell measurement outcome. -/
def teleportationTranscriptEquiv : teleportationLOCC.Transcript ≃ Fin 4 :=
  LOCCProtocol.oneWayTranscriptEquiv localBellMeasurement corrections

/-- The protocol records the corrected branch for each Bell label. -/
theorem teleportationLOCC_toInstrument :
    teleportationLOCC.toInstrument.reindex teleportationTranscriptEquiv.symm =
      localTeleportationInstrument :=
  LOCCProtocol.toInstrument_oneWay localBellMeasurement corrections

/-- Supply the shared Bell pair, run the protocol and remove Alice's empty register,
retaining her classical message. -/
def teleportationLOCCInstrument : Instrument Qubit Qubit (Fin 4) :=
  ((teleportationLOCC.toInstrument.reindex teleportationTranscriptEquiv.symm).preprocess
    (.ofIsometry (attachTeleportationResource Qubit bellState))).postprocess fun _ =>
      .ofIsometry (λ_ Qubit).hom

/-- The two instruments agree branch by branch on every input operator. -/
theorem teleportationLOCCInstrument_eq :
    teleportationLOCCInstrument = teleportationInstrument := by
  rw [teleportationLOCCInstrument, teleportationLOCC_toInstrument]
  apply Instrument.ext
  funext i
  apply CPQudit.hom_ext
  change Superoperator.conjugate (λ_ Qubit).hom.hom ∘ₗ
    (localTeleportationInstrument.branch i ∘ₗ
      Superoperator.conjugate (attachTeleportationResource Qubit bellState).hom) =
        teleportationInstrument.branch i
  rw [localTeleportationInstrument_branch, ← LinearMap.comp_assoc,
    ← Superoperator.conjugate_comp, ← hom_comp, Iso.inv_hom_id, hom_id,
    Superoperator.conjugate_id, LinearMap.id_comp]

/-- Keeping the four possible messages gives the feed-forward program's recorded channel. -/
theorem teleportationLOCC_record_eq_program :
    teleportationLOCCInstrument.record (ZBasis 4) = teleportationProgram.recordedChannel := by
  rw [teleportationLOCCInstrument_eq, teleportationProgram_eq_record]

end QuantumProgram
