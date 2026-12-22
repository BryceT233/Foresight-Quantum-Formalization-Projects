/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/GateTeleportProtocolCnot.lean: the resource CNOT and register
reordering in cnotGateTeleportResource_protocolReshape_eq_cnotOnRight correspond to
resource and setup_eq here, using two copies of FQFP's teleportationSetup.
AxQM/Postulates/API/GateTeleportCorrection.lean: gateTeleportCorrection corresponds to
correction with the local I, Z, X, J convention and two single-register instructions.
AxQM/NC/Ch4/Problem4_6.lean: bellPairsMeasurement_corrected_reducedRight_gateTeleportRegisterGenRef
motivates the reference guarantee, proved here by a branch identity on all operators.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Teleportation
import FQFP.CQM.Qudit.Channel.Dilation.Tensor
import FQFP.CQM.Qudit.Channel.KrausComposition

/-!
# CNOT by gate teleportation

Nielsen and Chuang, Problem 4.6. Prepare two Bell pairs with CNOT on the output halves.
Measure the two input pairs in the product Bell basis and apply one local correction
per output. The classical register stores the two Bell labels as a single number.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory Qudit
open scoped TensorProduct

namespace QuantumProgram.GateTeleportation

local notation "Q₂" => Qubit ⊗ Qubit

/-- An X component on the control propagates to the target. -/
def targetFlip (i : Fin 4) : Qubit ⟶ Qubit :=
  if i.val < 2 then 𝟙 Qubit else Qubit.pauliX.asHom

/-- A Z component on the target propagates to the control. -/
def controlPhase (j : Fin 4) : Qubit ⟶ Qubit :=
  if j.val % 2 = 0 then 𝟙 Qubit else Qubit.pauliZ.asHom

instance (i : Fin 4) : IsUnitary (targetFlip i) := by
  unfold targetFlip
  split <;> infer_instance

instance (j : Fin 4) : IsUnitary (controlPhase j) := by
  unfold controlPhase
  split <;> infer_instance

private theorem control_commute (i : Fin 4) :
    (corrections i ▷ Qubit) ≫ Qubit.CNOT =
      Qubit.CNOT ≫ (corrections i ⊗ₘ targetFlip i) := by
  apply hom_ext
  apply Qubit.pair_basis_ext
  intro a b
  rw [comp_apply, comp_apply, whiskerRight_apply, Qubit.CNOT_basis, tensorHom_tmul]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [corrections, targetFlip, Qubit.pauliX, Qubit.pauliZ, jGate,
      matrixToEnd_apply_basis (n := 2), Fin.sum_univ_two, TensorProduct.neg_tmul,
      Qubit.CNOT_basis]

private theorem target_commute (j : Fin 4) :
    (Qubit ◁ corrections j) ≫ Qubit.CNOT =
      Qubit.CNOT ≫ (controlPhase j ⊗ₘ corrections j) := by
  apply hom_ext
  apply Qubit.pair_basis_ext
  intro a b
  rw [comp_apply, comp_apply, whiskerLeft_apply, Qubit.CNOT_basis, tensorHom_tmul]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [corrections, controlPhase, Qubit.pauliX, Qubit.pauliZ, jGate,
      matrixToEnd_apply_basis (n := 2), Fin.sum_univ_two, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, Qubit.CNOT_basis]

/-- Feed-forward consists of two single-qubit gates. The right label controls a phase
on the left, and the left label controls a flip on the right. -/
def correction (i j : Fin 4) : UnitaryProgram (Q₂) :=
  .seq (.gateHom (.left .whole) (controlPhase j ≫ corrections i))
    (.gateHom (.right .whole) (corrections j ≫ targetFlip i))

/-- Moving the two ordinary teleportation corrections through CNOT gives the local program. -/
theorem correction_commute (i j : Fin 4) :
    Qubit.CNOT ≫ (correction i j).denoteHom = (corrections i ⊗ₘ corrections j) ≫ Qubit.CNOT := by
  change Qubit.CNOT ≫ ((controlPhase j ≫ corrections i) ▷ Qubit) ≫
    (Qubit ◁ (corrections j ≫ targetFlip i)) = _
  rw [← tensorHom_def, ← tensorHom_comp_tensorHom]
  conv_rhs => rw [tensorHom_def', Category.assoc, control_commute, ← Category.assoc,
    target_commute, Category.assoc]

/-- Four ancillas ordered as the two halves for the Bell measurements, then the two outputs.
CNOT is applied here before the input is supplied. -/
def resource : 𝟙_ Qudit ⟶ (Q₂) ⊗ (Q₂) :=
  (λ_ (𝟙_ Qudit)).inv ≫ (bellState ⊗ₘ bellState) ≫ tensorμ Qubit Qubit Qubit Qubit ≫
    ((Q₂) ◁ Qubit.CNOT)

instance : IsIsometry resource := by
  unfold resource
  rw [← id_tensorHom]
  infer_instance

/-- Attach the prepared state and group the two outputs before the two measured pairs. -/
def setup : (Q₂) ⟶ (Q₂) ⊗ ((Q₂) ⊗ (Q₂)) :=
  attachTeleportationResource (Q₂) resource ≫
    (tensorμ Qubit Qubit Qubit Qubit ▷ (Q₂)) ≫ (β_ _ _).hom

instance : IsIsometry setup := by
  unfold setup
  rw [← tensorHom_id]
  infer_instance

/-- Regrouping two ordinary teleportation preparations exposes CNOT on their output halves. -/
theorem setup_eq :
    setup = (teleportationSetup ⊗ₘ teleportationSetup) ≫ tensorμ Qubit (Q₂) Qubit (Q₂) ≫
      (Qubit.CNOT ▷ ((Q₂) ⊗ (Q₂))) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro x y
  rw [teleportationSetup_eq]
  let insert (v : Qubit.state) :=
    ((α_ Qubit Qubit Qubit).inv ≫ (β_ (Q₂) Qubit).hom).hom ∘ₗ
      TensorProduct.mk ℂ Qubit.state (Q₂).state v
  let prepare := (tensorμ Qubit Qubit Qubit Qubit ≫ ((Q₂) ◁ Qubit.CNOT)).hom
  let group := ((α_ (Q₂) (Q₂) (Q₂)).inv ≫
    (tensorμ Qubit Qubit Qubit Qubit ▷ (Q₂)) ≫ (β_ _ _).hom).hom
  have h : group ∘ₗ TensorProduct.mk ℂ (Q₂).state ((Q₂) ⊗ (Q₂)).state (x ⊗ₜ[ℂ] y) ∘ₗ prepare =
      (tensorμ Qubit (Q₂) Qubit (Q₂) ≫ (Qubit.CNOT ▷ ((Q₂) ⊗ (Q₂)))).hom ∘ₗ
        TensorProduct.map (insert x) (insert y) := by
    apply TensorProduct.ext_fourfold'
    intros
    rfl
  exact LinearMap.congr_fun h (bellState (1 : ℂ) ⊗ₜ[ℂ] bellState (1 : ℂ))

/-- The two Bell measurements, with the control label first in the product index. -/
def measurementBasis : OrthonormalBasis (Fin 16) ℂ ((Q₂) ⊗ (Q₂)).state :=
  (bellBasis.tensorProduct bellBasis).reindex finProdFinEquiv

/-- Only the preparation uses the pre-entangled resource. The continuation is local. -/
def program : FeedForwardProgram (Q₂) ((Q₂) ⊗ ((Q₂) ⊗ (Q₂))) (Q₂) 16 where
  prepare := QuantumChannel.ofIsometry setup
  measure := Instrument.read (Q₂) measurementBasis
  onResult k :=
    let ij : Fin 4 × Fin 4 := finProdFinEquiv.symm k
    correction ij.1 ij.2

private def project {H K : Qudit} (v : K.state) : (H ⊗ K).state →ₗ[ℂ] H.state :=
  ((TensorProduct.mk ℂ H.state K.state).flip v).adjoint

private theorem project_pair (i j : Fin 4) :
    project (H := Q₂) (bellBasis i ⊗ₜ[ℂ] bellBasis j) ∘ₗ
      (tensorμ Qubit (Q₂) Qubit (Q₂) ≫ (Qubit.CNOT ▷ ((Q₂) ⊗ (Q₂)))).hom =
    Qubit.CNOT.hom ∘ₗ TensorProduct.map (project (H := Qubit) (bellBasis i))
      (project (H := Qubit) (bellBasis j)) := by
  apply TensorProduct.ext_fourfold'
  intro a b c d
  change project (H := Q₂) (K := (Q₂) ⊗ (Q₂)) (bellBasis i ⊗ₜ[ℂ] bellBasis j)
      (Qubit.CNOT (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d)) =
    Qubit.CNOT (project (H := Qubit) (bellBasis i) (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ]
      project (H := Qubit) (bellBasis j) (c ⊗ₜ[ℂ] d))
  unfold project
  rw [Superoperator.adjoint_tensorInsertion_apply, Superoperator.adjoint_tensorInsertion_apply,
    Superoperator.adjoint_tensorInsertion_apply, TensorProduct.inner_tmul,
    TensorProduct.smul_tmul_smul, map_smul]

private theorem corrected (i j : Fin 4) :
    (correction i j).denoteHom.hom ∘ₗ project (H := Q₂) (bellBasis i ⊗ₜ[ℂ] bellBasis j) ∘ₗ
      setup.hom = (1 / 4 : ℂ) • Qubit.CNOT.hom := by
  have h (k : Fin 4) : (corrections k).hom ∘ₗ project (H := Qubit) (bellBasis k) ∘ₗ
      teleportationSetup.hom = (1 / 2 : ℂ) • LinearMap.id := by
    rw [project, bellContraction_setup, ← teleportationKraus_eq_comp_measurement,
      teleportationKraus_eq_smul]
  rw [setup_eq, hom_comp, ← LinearMap.comp_assoc (teleportationSetup ⊗ₘ teleportationSetup).hom,
    project_pair, LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← hom_comp, correction_commute,
    hom_comp, hom_tensorHom, hom_tensorHom, ← TensorProduct.map_comp, LinearMap.comp_assoc,
    ← TensorProduct.map_comp, h, h]
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.id_apply, TensorProduct.smul_tmul_smul, map_smul,
    LinearMap.smul_apply]
  norm_num

/-- Each corrected branch implements the CNOT channel with weight 1/16, on all operators. -/
theorem implements : program.toInstrument.ImplementsWithWeights
    (QuantumChannel.ofIsometry Qubit.CNOT) (Convexity.StdSimplex.uniform (Fin 16)) := by
  intro k A
  change (Superoperator.conjugate (program.onResult k).denoteHom.hom ∘ₗ
    Superoperator.conjugate (project (H := Q₂) (measurementBasis k)) ∘ₗ
    Superoperator.conjugate setup.hom) A = _
  rw [← Superoperator.conjugate_comp, ← Superoperator.conjugate_comp,
    measurementBasis, OrthonormalBasis.reindex_apply, OrthonormalBasis.tensorProduct_apply]
  let ij : Fin 4 × Fin 4 := finProdFinEquiv.symm k
  change Superoperator.conjugate ((correction ij.1 ij.2).denoteHom.hom ∘ₗ _ ∘ₗ _) A = _
  rw [corrected, Superoperator.conjugate_smul, LinearMap.smul_apply]
  simp only [map_div₀, map_one, map_ofNat]
  norm_num
  rfl

/-- Every pair of Bell outcomes has the same probability for every mixed input. -/
theorem probability (ρ : Density (Q₂)) (k : Fin 16) :
    program.toInstrument.probability ρ k = 1 / 16 := by
  rw [implements.probability]
  norm_num

/-- The complete classical record is uniform and independent of the quantum output. -/
theorem recordedChannel_map (ρ : Density (Q₂)) :
    program.recordedChannel.map ρ =
      let p := Convexity.StdSimplex.uniform (Fin 16)
      (ρ.map Qubit.CNOT).tensor (Density.mixture p.weights p.weights_nonneg
        p.total_of_fintype fun k => Density.pure (UnitState.ofBasis (ZBasis 16) k)) := by
  rw [← FeedForwardProgram.record_toInstrument, implements.record_map,
    QuantumChannel.map_ofIsometry]

/-- Discarding the classical record implements CNOT as an equality of channels. -/
theorem forget_record :
    (QuantumChannel.partialTraceRight (Q₂) (std 16)).comp program.recordedChannel =
      QuantumChannel.ofIsometry Qubit.CNOT := by
  rw [← FeedForwardProgram.record_toInstrument, Instrument.partialTraceRight_comp_record,
    implements.toChannel]

/-- Keeping a reference system does not change the distribution of the Bell labels. -/
theorem probability_tensor_id (R : Qudit) (ρ : Density ((Q₂) ⊗ R)) (k : Fin 16) :
    (program.toInstrument.tensorRight (.id R)).probability ρ k = 1 / 16 := by
  rw [(implements.tensorRight (.id R)).probability]
  norm_num

/-- Every outcome gives the ideal joint output, even for an entangled reference. -/
theorem conditional_tensor_id (R : Qudit) (ρ : Density ((Q₂) ⊗ R)) (k : Fin 16) :
    (program.toInstrument.tensorRight (.id R)).conditional ρ k
      (by rw [probability_tensor_id]; norm_num) =
      ρ.map (Qubit.CNOT ⊗ₘ 𝟙 R) := by
  rw [(implements.tensorRight (.id R)).conditional, ← QuantumChannel.ofIsometry_id,
    ← QuantumChannel.ofIsometry_tensor, QuantumChannel.map_ofIsometry]

end QuantumProgram.GateTeleportation
