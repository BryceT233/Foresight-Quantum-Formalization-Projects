/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Command.Measurement
public import FQFP.QuantumProgram.Circuit.Unitary
public import FQFP.CQM.Qudit.Measurement.ClassicalRegister
public import FQFP.CQM.Qudit.Measurement.Sequential

/-!
# Measurement followed by classical feed-forward

A program prepares its memory, measures a finite outcome into a classical register,
and executes the unitary program selected by that register. The channel semantics
represents the classical register in the computational basis.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit

namespace QuantumProgram

/-- A preparation, a measurement with write-back, and a unitary continuation for each label. -/
structure FeedForwardProgram (H M K : Qudit) (m : ℕ) where
  /-- Prepare the memory on which the instrument acts. -/
  prepare : QuantumChannel H M
  /-- Measure the memory, leaving the quantum output on the retained subsystem. -/
  measure : Instrument M K (Fin m)
  /-- Choose the next unitary program from the stored measurement result. -/
  onResult : Fin m → UnitaryProgram K

namespace FeedForwardProgram

variable {H M K : Qudit} {m : ℕ} (p : FeedForwardProgram H M K m)

/-- Run one outcome, overwriting the old label before executing the conditional gate. -/
noncomputable def runBranch (s : CQState (Fin m) H) (i : Fin m) : CQState (Fin m) K :=
  let measured := measurementBranch p.measure (fun label _ => label) (s.map p.prepare) i
  measured.map (p.onResult measured.store).toChannel

/-- Keep the measured label together with the output of its unitary continuation. -/
noncomputable def toInstrument : Instrument H K (Fin m) :=
  (p.measure.preprocess p.prepare).postprocess fun i => (p.onResult i).toChannel

/-- Execute the program as a channel with an explicit classical output register. -/
noncomputable def recordedChannel : QuantumChannel H (K ⊗ std m) :=
  (QuantumChannel.controlled (ZBasis m) (fun i => (p.onResult i).toChannel)).comp
    ((p.measure.record (ZBasis m)).comp p.prepare)

/-- Recording the instrument implements the program's explicit classical control. -/
theorem record_toInstrument : p.toInstrument.record (ZBasis m) = p.recordedChannel := by
  rw [toInstrument, Instrument.record_postprocess, recordedChannel]
  congr 1
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  change _ = (p.measure.record (ZBasis m)).toSuperoperator (p.prepare.toSuperoperator A)
  rw [Instrument.record_apply, Instrument.record_apply]
  rfl

/-- Reading a block of the output recovers the same operator as executing that branch. -/
theorem read_recordedChannel (s : CQState (Fin m) H) (i : Fin m) :
    (Instrument.read K (ZBasis m)).branch i (p.recordedChannel.toSuperoperator s.op) =
      (p.runBranch s i).op := by
  rw [← p.record_toInstrument, Instrument.read_record]
  rfl

end FeedForwardProgram

end QuantumProgram
