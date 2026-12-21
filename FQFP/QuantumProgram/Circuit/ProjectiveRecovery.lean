/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/ProjectiveRecovery.lean: projective syndromes with conditional
unitaries and completeness of the corrected Kraus family.
Here the corrections are unitary programs with an explicit classical register.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.FeedForward

/-!
# Recovery by a projective syndrome measurement

Measure a syndrome without resolving the individual vectors in its subspace,
then run the unitary circuit selected by that syndrome. The program and the
instrument of corrected Kraus operators agree even with the outcome retained.
-/

@[expose] public noncomputable section

open CategoryTheory Qudit

namespace QuantumProgram

/-- A projective syndrome measurement with one correction program per outcome. -/
structure ProjectiveRecovery (H : Qudit) (m : ℕ) where
  /-- Effect of each syndrome. -/
  syndrome : Fin m → Operator H
  /-- Each syndrome effect is an orthogonal projector. -/
  isStarProjection_syndrome : ∀ i, IsStarProjection (syndrome i)
  /-- The syndrome subspaces resolve the identity. -/
  sum_syndrome : ∑ i, syndrome i = 1
  /-- Unitary correction chosen by the stored syndrome. -/
  correction : Fin m → UnitaryProgram H

namespace ProjectiveRecovery

variable {H : Qudit} {m : ℕ} (p : ProjectiveRecovery H m)

/-- The projective measurement has one Kraus operator per outcome. -/
theorem adjoint_syndrome_comp_self (i : Fin m) :
    (p.syndrome i).adjoint ∘ₗ p.syndrome i = p.syndrome i := by
  have hp := p.isStarProjection_syndrome i
  rw [show (p.syndrome i).adjoint = p.syndrome i from hp.isSelfAdjoint]
  exact hp.isIdempotentElem.eq

/-- The projectors form a normalized Kraus family. -/
theorem syndrome_normalized : ∑ i, (p.syndrome i).adjoint ∘ₗ p.syndrome i = 1 := by
  simp only [p.adjoint_syndrome_comp_self, p.sum_syndrome]

/-- First store the measured syndrome, then use it to select a correction. -/
def toProgram : FeedForwardProgram H H H m where
  prepare := .id H
  measure := .ofOperators p.syndrome p.syndrome_normalized
  onResult := p.correction

/-- Amplitude operator of a complete branch, including its correction. -/
def branchOperator (i : Fin m) : Operator H :=
  (p.correction i).toOperator ∘ₗ p.syndrome i

/-- The correction leaves the syndrome effect unchanged. -/
theorem adjoint_branchOperator_comp_self (i : Fin m) :
    (p.branchOperator i).adjoint ∘ₗ p.branchOperator i = p.syndrome i := by
  have hu : (p.correction i).toOperator.adjoint ∘ₗ (p.correction i).toOperator = LinearMap.id :=
    hom_adjoint_comp_of_isIsometry (p.correction i).denoteHom
  rw [branchOperator, LinearMap.adjoint_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (p.syndrome i), hu, LinearMap.id_comp,
    p.adjoint_syndrome_comp_self]

/-- The corrected Kraus operators together preserve trace. -/
theorem normalized : ∑ i, (p.branchOperator i).adjoint ∘ₗ p.branchOperator i = 1 := by
  simp only [p.adjoint_branchOperator_comp_self, p.sum_syndrome]

/-- Keep the measured syndrome alongside the corrected state. -/
def toInstrument : Instrument H H (Fin m) :=
  .ofOperators p.branchOperator p.normalized

/-- Apply recovery and forget the measured syndrome. -/
def toChannel : QuantumChannel H H :=
  .ofKraus p.branchOperator p.normalized

/-- The unnormalized branch acts by its corrected Kraus operator. -/
theorem toInstrument_branch (i : Fin m) :
    p.toInstrument.branch i = Superoperator.conjugate (p.branchOperator i) := rfl

/-- The corrected instrument equals the projective measurement followed by feedback. -/
theorem toInstrument_eq_postprocess :
    p.toInstrument = p.toProgram.measure.postprocess (fun i => (p.correction i).toChannel) := by
  apply Instrument.ext
  funext i
  exact CPMap.ext (Superoperator.conjugate_comp (p.syndrome i) (p.correction i).toOperator)

/-- The syndrome probability is the Born weight of its projector. -/
theorem probability_toInstrument (ρ : Density H) (i : Fin m) :
    p.toInstrument.probability ρ i = ρ.expectation (p.syndrome i) := by
  rw [Instrument.probability, p.toInstrument_branch, Superoperator.trace_conjugate,
    p.adjoint_branchOperator_comp_self]
  rfl

/-- Summing the corrected branches gives the Kraus recovery channel. -/
theorem toChannel_toInstrument : p.toInstrument.toChannel = p.toChannel := rfl

/-- The measured program and the corrected instrument have the same joint output. -/
theorem recordedChannel_eq_record :
    p.toProgram.recordedChannel = p.toInstrument.record (ZBasis m) := by
  rw [p.toInstrument_eq_postprocess, Instrument.record_postprocess,
    FeedForwardProgram.recordedChannel]
  simp only [toProgram, QuantumChannel.comp_id]

/-- Each execution branch writes its label and applies the corresponding correction.
This also describes zero-probability branches without conditioning. -/
theorem runBranch (s : CQState (Fin m) H) (i : Fin m) :
    (p.toProgram.runBranch s i).store = i ∧
      (p.toProgram.runBranch s i).op = Superoperator.conjugate (p.branchOperator i) s.op := by
  refine ⟨rfl, ?_⟩
  rw [← FeedForwardProgram.read_recordedChannel, p.recordedChannel_eq_record,
    Instrument.read_record, p.toInstrument_branch]

/-- Discarding the classical register implements the recovery channel on all inputs. -/
theorem forget_record :
    (QuantumChannel.partialTraceRight H (std m)).comp p.toProgram.recordedChannel =
      p.toChannel := by
  rw [p.recordedChannel_eq_record, Instrument.partialTraceRight_comp_record,
    p.toChannel_toInstrument]

end ProjectiveRecovery

end QuantumProgram
