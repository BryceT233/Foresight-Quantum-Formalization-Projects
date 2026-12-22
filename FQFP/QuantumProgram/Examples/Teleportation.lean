/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/Teleportation.lean: the coherent four-term Bell expansion.
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.QuantumProgram.Examples.BellPreparation
public import FQFP.QuantumProgram.Circuit.FeedForward
public import FQFP.CQM.Qudit.Teleportation.Instrument

/-!
# Teleportation with a classical outcome register

Prepare the two ancillas with the Bell circuit. Group Alice's input and ancilla together
for a measurement in the Bell basis. Write the outcome in the four-dimensional classical
register and read that register to select Bob's correction, in the order I, Z, X, J.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct

namespace QuantumProgram

noncomputable section

private theorem preparedBellKet_eq : ketArrow (bellPreparation.denoteHom zeroZero) = bellState := by
  rw [bellPreparation_zeroZero, bellState_eq_ketArrow]
  change ketArrow ((1 : ℂ) • bellBasis 0) = ketArrow (bellBasis 0)
  rw [one_smul]

/-- Attach the circuit's Bell pair to the input and order memory as Bob, then Alice's pair. -/
def teleportationSetup : Qubit ⟶ Qubit ⊗ (Qubit ⊗ Qubit) :=
  attachTeleportationResource Qubit (ketArrow (bellPreparation.denoteHom zeroZero)) ≫
    (β_ (Qubit ⊗ Qubit) Qubit).hom

/-- The circuit prepares the normalized Bell resource with Bob's qubit first. -/
theorem teleportationSetup_eq :
    teleportationSetup = attachTeleportationResource Qubit bellState ≫
      (β_ (Qubit ⊗ Qubit) Qubit).hom := by
  rw [teleportationSetup, preparedBellKet_eq]

instance : IsIsometry teleportationSetup := by
  rw [teleportationSetup_eq]
  infer_instance

/-- Prepare the ancillas, measure Alice's pair, write the label and correct Bob's qubit
using the stored label. The output contains both Bob's qubit and the classical register. -/
def teleportationProgram : FeedForwardProgram Qubit (Qubit ⊗ (Qubit ⊗ Qubit)) Qubit 4 where
  prepare := QuantumChannel.ofIsometry teleportationSetup
  measure := Instrument.read Qubit bellBasis
  onResult i := .gateHom .whole (corrections i)

private theorem bellContraction (i : Fin 4) :
    ((TensorProduct.mk ℂ Qubit.state (Qubit ⊗ Qubit).state).flip (bellBasis i)).adjoint ∘ₗ
      (β_ (Qubit ⊗ Qubit) Qubit).hom.hom =
        ((qubitBellEffects i ▷ Qubit) ≫ (λ_ Qubit).hom).hom := by
  apply TensorProduct.ext'
  intro a b
  change ((TensorProduct.mk ℂ Qubit.state (Qubit ⊗ Qubit).state).flip (bellBasis i)).adjoint
    (b ⊗ₜ[ℂ] a) = (λ_ Qubit).hom ((qubitBellEffects i ▷ Qubit) (a ⊗ₜ[ℂ] b))
  rw [Superoperator.adjoint_tensorInsertion_apply, whiskerRight_apply, leftUnitor_hom_apply,
    qubitBellEffects_eq_braArrow]
  rfl

/-- Projecting the measured pair onto a Bell vector gives the uncorrected Kraus operator. -/
theorem bellContraction_setup (i : Fin 4) :
    ((TensorProduct.mk ℂ Qubit.state (Qubit ⊗ Qubit).state).flip (bellBasis i)).adjoint ∘ₗ
      teleportationSetup.hom = teleportationMeasurementKraus i := by
  rw [teleportationSetup_eq, hom_comp, ← LinearMap.comp_assoc, bellContraction, ← hom_comp]
  simp only [teleportationMeasurementKraus, teleportationBranch, Category.comp_id]

/-- Before measurement, each Bell component carries Bob's inverse correction with amplitude ½. -/
theorem teleportationSetup_eq_sum_bell (x : Qubit.state) :
    teleportationSetup x = ∑ i, (1 / 2 : ℂ) •
      (((corrections i).hom.adjoint x) ⊗ₜ[ℂ] bellBasis i) := by
  have branch (i : Fin 4) : teleportationMeasurementKraus i x =
      (1 / 2 : ℂ) • (corrections i).hom.adjoint x := by
    rw [← hom_adjoint_apply_of_isIsometry (corrections i) (teleportationMeasurementKraus i x)]
    have hc := LinearMap.congr_fun (teleportationKraus_eq_comp_measurement i).symm x
    rw [LinearMap.comp_apply, teleportationKraus_eq_smul] at hc
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  apply InnerProductSpace.ext_inner_left_basis ((ZBasis 2).tensorProduct bellBasis).toBasis
  rintro ⟨j, i⟩
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply]
  have hv := LinearMap.congr_fun (bellContraction_setup i) x
  change ((TensorProduct.mk ℂ Qubit.state (Qubit ⊗ Qubit).state).flip (bellBasis i)).adjoint
    (teleportationSetup x) = _ at hv
  have hinner := LinearMap.adjoint_inner_right
    ((TensorProduct.mk ℂ Qubit.state (Qubit ⊗ Qubit).state).flip (bellBasis i))
    (ZBasis 2 j) (teleportationSetup x)
  rw [hv, branch] at hinner
  refine hinner.symm.trans ?_
  simp [inner_sum, inner_smul_right, TensorProduct.inner_tmul, bellBasis.inner_eq_ite]

/-- The feed-forward program implements the corrected instrument on all four branches. -/
theorem teleportationProgram_toInstrument :
    teleportationProgram.toInstrument = teleportationInstrument := by
  apply Instrument.ext
  funext i
  apply CPQudit.hom_ext
  change (QuantumChannel.ofIsometry (corrections i)).toSuperoperator ∘ₗ
    (Superoperator.conjugate
      ((TensorProduct.mk ℂ Qubit.state (Qubit ⊗ Qubit).state).flip (bellBasis i)).adjoint ∘ₗ
        Superoperator.conjugate teleportationSetup.hom) = teleportationInstrument.branch i
  rw [← Superoperator.conjugate_comp, bellContraction_setup, teleportationInstrument_branch,
    teleportationBranchMap_eq_comp_measurement]

/-- The output with its classical label agrees with the corrected teleportation instrument. -/
theorem teleportationProgram_eq_record :
    teleportationProgram.recordedChannel = teleportationInstrument.record (ZBasis 4) := by
  rw [← FeedForwardProgram.record_toInstrument, teleportationProgram_toInstrument]

/-- Outcome `i` overwrites the classical register and carries one quarter of the input operator. -/
theorem teleportationProgram_runBranch (s : CQState (Fin 4) Qubit) (i : Fin 4) :
    (teleportationProgram.runBranch s i).store = i ∧
      (teleportationProgram.runBranch s i).op = (1 / 4 : ℂ) • s.op := by
  refine ⟨rfl, ?_⟩
  rw [← FeedForwardProgram.read_recordedChannel, teleportationProgram_eq_record,
    Instrument.read_record, teleportationInstrument_branch, teleportationBranchMap_apply]

/-- Discarding only the classical record gives the teleportation channel on all operators. -/
theorem teleportationProgram_forget_record :
    (QuantumChannel.partialTraceRight Qubit (std 4)).comp teleportationProgram.recordedChannel =
      Qudit.teleportationChannel := by
  rw [teleportationProgram_eq_record, Instrument.partialTraceRight_comp_record,
    teleportationInstrument_toChannel]

end

end QuantumProgram
