/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Sequential
public import FQFP.CQM.Qudit.ResourceTheory.LOCCComposition

/-!
# Complete classical transcripts of LOCC protocols

A transcript records all announced measurement results along a path. Its type changes
with the selected continuation. The instrument keeps the quantum state and the whole
transcript together, including zero operations for impossible paths.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit.LOCCProtocol

variable {A B C D E F : Qudit}

/-- Complete paths through the protocol tree. Only measurements add a message. -/
def Transcript {A B C D : Qudit} (P : LOCCProtocol A B C D) : Type :=
  match P with
  | .terminal => Unit
  | .aliceMeasure n _ k => (i : Fin n) × (k i).Transcript
  | .bobMeasure n _ k => (i : Fin n) × (k i).Transcript
  | @aliceUnitary _ _ _ _ _ _ _ k => k.Transcript
  | @bobUnitary _ _ _ _ _ _ _ k => k.Transcript

instance (P : LOCCProtocol A B C D) : Fintype P.Transcript := by
  induction P with
  | terminal => exact inferInstanceAs (Fintype Unit)
  | aliceMeasure n _ k ih | bobMeasure n _ k ih =>
    exact inferInstanceAs (Fintype ((i : Fin n) × (k i).Transcript))
  | aliceUnitary _ _ ih | bobUnitary _ _ ih => exact ih

/-- The instrument with one CP operation for every complete transcript. -/
def toInstrument {A B C D : Qudit} (P : LOCCProtocol A B C D) :
    Instrument (A ⊗ B) (C ⊗ D) P.Transcript :=
  match P with
  | .terminal => .ofChannel (.id _)
  | .aliceMeasure _ I k =>
    (I.tensorRight (.id _)).bindSigma fun i => (k i).toInstrument
  | .bobMeasure _ I k =>
    (I.tensorLeft (.id _)).bindSigma fun i => (k i).toInstrument
  | @aliceUnitary _ _ _ _ _ U _ k =>
    k.toInstrument.preprocess ((QuantumChannel.ofIsometry U).tensor (.id _))
  | @bobUnitary _ _ _ _ _ U _ k =>
    k.toInstrument.preprocess ((QuantumChannel.id _).tensor (.ofIsometry U))

/-- Discarding the entire transcript recovers the protocol's unread channel. -/
theorem toChannel_toInstrument (P : LOCCProtocol A B C D) :
    P.toInstrument.toChannel = P.toChannel := by
  induction P with
  | terminal => exact Instrument.toChannel_ofChannel _
  | aliceMeasure _ _ k ih | bobMeasure _ _ k ih =>
    rw [toInstrument, toChannel]
    refine (Instrument.toChannel_bindSigma _ (fun i => (k i).toInstrument)).trans ?_
    simp only [ih]
  | aliceUnitary _ _ ih | bobUnitary _ _ ih =>
    rw [toInstrument, toChannel, ← ih]
    exact Instrument.toChannel_preprocess _ _

/-- Every possible path satisfies the postcondition exactly when the instrument's
conditional output satisfies it for every transcript of positive probability. -/
theorem ensures_iff_forall_transcript (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B))
    (R : Density (C ⊗ D) → Prop) :
    P.Ensures ρ R ↔ ∀ t (ht : 0 < P.toInstrument.probability ρ t),
      R (P.toInstrument.conditional ρ t ht) := by
  induction P with
  | @terminal X Y =>
    change R ρ ↔ ∀ t (ht : 0 < (Instrument.ofChannel (QuantumChannel.id (X ⊗ Y))).probability ρ t),
      R ((Instrument.ofChannel (QuantumChannel.id (X ⊗ Y))).conditional ρ t ht)
    constructor
    · intro h t ht
      rw [Instrument.conditional_ofChannel, QuantumChannel.map_id]
      exact h
    · intro h
      have ht : 0 < (Instrument.ofChannel (QuantumChannel.id _)).probability ρ () := by
        rw [Instrument.probability_ofChannel]
        exact one_pos
      simpa only [Instrument.conditional_ofChannel, QuantumChannel.map_id]
        using h () ht
  | aliceMeasure _ _ k ih | bobMeasure _ _ k ih =>
    rw [toInstrument, Ensures]
    refine Iff.trans ?_ (Instrument.forall_conditional_bindSigma_iff _
      (fun i => (k i).toInstrument) ρ R).symm
    exact forall_congr' fun i => forall_congr' fun _ => ih i _ R
  | aliceUnitary _ _ ih | bobUnitary _ _ ih => exact ih _ R

/-- Deterministic conversion is equality to the target on every possible transcript. -/
theorem transforms_iff_forall_transcript (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B))
    (σ : Density (C ⊗ D)) :
    P.Transforms ρ σ ↔ ∀ t (ht : 0 < P.toInstrument.probability ρ t),
      P.toInstrument.conditional ρ t ht = σ :=
  P.ensures_iff_forall_transcript ρ (· = σ)

/-- For a pure target it suffices to check the output after discarding the transcript. -/
theorem transforms_pure_iff_map_eq (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B))
    (ψ : UnitState (C ⊗ D)) :
    P.Transforms ρ (Density.pure ψ) ↔ P.toChannel.map ρ = Density.pure ψ := by
  refine ⟨Transforms.map_eq, fun h => ?_⟩
  rw [transforms_iff_forall_transcript]
  rw [← P.toChannel_toInstrument] at h
  exact P.toInstrument.conditional_eq_of_map_eq_pure h

/-- Split the record of sequential execution at the boundary between the two protocols. -/
def seqTranscriptEquiv {A B C D : Qudit} (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F) :
    (P.seq Q).Transcript ≃ P.Transcript × Q.Transcript := by
  induction P with
  | terminal => exact (Equiv.punitProd _).symm
  | aliceMeasure _ _ _ ih | bobMeasure _ _ _ ih =>
    exact (Equiv.sigmaCongrRight fun i => ih i Q).trans
      (Equiv.sigmaProdDistrib _ _).symm
  | aliceUnitary _ _ ih | bobUnitary _ _ ih => exact ih Q

/-- Every branch of a composition acts by applying its two branch maps in order,
including on zero-probability transcripts. -/
theorem branch_seq (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F)
    (s : P.Transcript) (t : Q.Transcript) (X : Operator (A ⊗ B)) :
    (P.seq Q).toInstrument.branch ((P.seqTranscriptEquiv Q).symm (s, t)) X =
      Q.toInstrument.branch t (P.toInstrument.branch s X) := by
  induction P with
  | terminal => rfl
  | aliceMeasure n I k ih | bobMeasure n I k ih =>
    change (i : Fin n) × (k i).Transcript at s
    obtain ⟨i, u⟩ := s
    exact ih i Q u t _
  | aliceUnitary _ _ ih | bobUnitary _ _ ih => exact ih Q s t _

/-- After splitting the transcript, the composite instrument keeps both outcome labels. -/
theorem toInstrument_seq (P : LOCCProtocol A B C D) (Q : LOCCProtocol C D E F) :
    (P.seq Q).toInstrument.reindex (P.seqTranscriptEquiv Q).symm =
      P.toInstrument.bind (fun _ => Q.toInstrument) := by
  apply Instrument.ext
  funext p
  obtain ⟨s, t⟩ := p
  apply CPQudit.hom_ext
  exact LinearMap.ext (P.branch_seq Q s t)

variable {n : ℕ} (I : Instrument A C (Fin n)) (V : Fin n → (B ⟶ D))
    [∀ i, IsUnitary (V i)]

/-- A one-way protocol announces exactly Alice's label. -/
def oneWayTranscriptEquiv : (oneWay I V).Transcript ≃ Fin n :=
  Equiv.sigmaUnique (Fin n) (fun _ => Unit)

/-- With the single announced label, the recorded instrument is Alice's measurement
followed by Bob's conditional correction. -/
theorem toInstrument_oneWay :
    (oneWay I V).toInstrument.reindex (oneWayTranscriptEquiv I V).symm =
      (I.tensorRight (QuantumChannel.id B)).postprocess fun i =>
        (QuantumChannel.id C).tensor (QuantumChannel.ofIsometry (V i)) := rfl

end Qudit.LOCCProtocol
