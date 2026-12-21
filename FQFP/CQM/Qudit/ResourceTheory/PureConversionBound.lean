/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCCTranscript
public import FQFP.CQM.Qudit.State.Spectral.Excess
import FQFP.CQM.Qudit.Channel.Composite

/-!
# Spectral constraints on deterministic local conversions to pure states

For each threshold the excess of either input marginal is at most that of the pure
target. After a local measurement the average remote marginal is unchanged. Convexity
therefore bounds its excess. To handle mixed conditional outputs we refine the input
of each subtree into pure states. Each component with nonzero weight must produce
the same pure target, and on pure components the two marginal bounds coincide.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {A B C D : Qudit} {ι : Type*} [Fintype ι] {t r : ℝ}

/-- Discarding an instrument result preserves a uniform excess bound after any channel. -/
theorem Instrument.spectralExcess_le_of_conditional (I : Instrument A B ι) (ρ : Density A)
    (Φ : QuantumChannel B C)
    (h : ∀ i (hi : 0 < I.probability ρ i), (Φ.map (I.conditional ρ i hi)).spectralExcess t ≤ r) :
    (Φ.map (I.toChannel.map ρ)).spectralExcess t ≤ r := by
  let e := I.outputEnsemble ρ (I.toChannel.map ρ)
  have he : (e.map Φ).mix = Φ.map (I.toChannel.map ρ) := by
    rw [Ensemble.mix_map, Instrument.mix_outputEnsemble]
  rw [← he]
  apply Ensemble.spectralExcess_mix_le_of_forall
  intro i hi
  have hp := (I.probability_nonneg ρ i).lt_of_ne (Ne.symm hi)
  simpa only [e, Ensemble.map, outputEnsemble, Ensemble.ofWeights, dite_eq_left hp] using h i hp

namespace LOCCProtocol

private theorem bound_of_pure (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B))
    (φ : UnitState (C ⊗ D)) (h : P.Transforms ρ (Density.pure φ))
    (hψ : ∀ ψ : UnitState (A ⊗ B), P.Transforms (Density.pure ψ) (Density.pure φ) →
      (Density.pure ψ).partialTraceRight.spectralExcess t ≤ r ∧
      (Density.pure ψ).partialTraceLeft.spectralExcess t ≤ r) :
    ρ.partialTraceRight.spectralExcess t ≤ r ∧ ρ.partialTraceLeft.spectralExcess t ≤ r := by
  let e := ρ.spectralEnsemble
  have he : (e.map P.toChannel).mix = Density.pure φ := by
    rw [Ensemble.mix_map, Density.mix_spectralEnsemble, h.map_eq]
  have hi (i) (hp : e.weight i ≠ 0) :=
    hψ (UnitState.ofBasis ρ.eigenbasis i) ((P.transforms_pure_iff_map_eq _ φ).mpr
      ((e.map P.toChannel).state_eq_of_mix_eq_pure he i hp))
  constructor
  · rw [← QuantumChannel.map_partialTraceRight, ← ρ.mix_spectralEnsemble, ← Ensemble.mix_map]
    exact Ensemble.spectralExcess_mix_le_of_forall _ fun i hp => (hi i hp).1
  · rw [← QuantumChannel.map_partialTraceLeft, ← ρ.mix_spectralEnsemble, ← Ensemble.mix_map]
    exact Ensemble.spectralExcess_mix_le_of_forall _ fun i hp => (hi i hp).2

/-- A deterministic conversion to a pure state bounds the excess of both input marginals.
All intermediate local systems and instruments are unrestricted. -/
theorem Transforms.spectralExcess_le {P : LOCCProtocol A B C D} {ρ : Density (A ⊗ B)}
    {φ : UnitState (C ⊗ D)} (h : P.Transforms ρ (Density.pure φ)) (ht : 0 ≤ t) :
    ρ.partialTraceRight.spectralExcess t ≤ (Density.pure φ).partialTraceRight.spectralExcess t ∧
    ρ.partialTraceLeft.spectralExcess t ≤ (Density.pure φ).partialTraceRight.spectralExcess t := by
  induction P with
  | terminal =>
    change ρ = Density.pure φ at h
    rw [h, Density.spectralExcess_partialTrace_eq (Density.isPure_pure φ) ht]
    exact ⟨le_rfl, le_rfl⟩
  | aliceMeasure n I k ih =>
    refine bound_of_pure _ _ _ h fun ψ hψ => ?_
    have hb := (I.tensorRight (QuantumChannel.id _)).spectralExcess_le_of_conditional
      (Density.pure ψ) (QuantumChannel.partialTraceLeft _ _) (t := t)
      (r := (Density.pure φ).partialTraceRight.spectralExcess t)
      (fun i hi => (ih i (hψ i hi)).2)
    rw [QuantumChannel.map_partialTraceLeft, Instrument.toChannel_tensorRight,
      QuantumChannel.partialTraceLeft_map_tensor, QuantumChannel.map_id] at hb
    rw [Density.spectralExcess_partialTrace_eq (Density.isPure_pure ψ) ht]
    exact ⟨hb, hb⟩
  | bobMeasure n I k ih =>
    refine bound_of_pure _ _ _ h fun ψ hψ => ?_
    have ha := (I.tensorLeft (QuantumChannel.id _)).spectralExcess_le_of_conditional
      (Density.pure ψ) (QuantumChannel.partialTraceRight _ _) (t := t)
      (r := (Density.pure φ).partialTraceRight.spectralExcess t)
      (fun i hi => (ih i (hψ i hi)).1)
    rw [QuantumChannel.map_partialTraceRight, Instrument.toChannel_tensorLeft,
      QuantumChannel.partialTraceRight_map_tensor, QuantumChannel.map_id] at ha
    rw [← Density.spectralExcess_partialTrace_eq (Density.isPure_pure ψ) ht]
    exact ⟨ha, ha⟩
  | aliceUnitary U k ih | bobUnitary U k ih =>
    have hb := ih h
    simpa only [QuantumChannel.partialTraceLeft_map_tensor,
      QuantumChannel.partialTraceRight_map_tensor, QuantumChannel.map_id,
      QuantumChannel.map_ofIsometry, Density.spectralExcess_map _ _ ht] using hb

end LOCCProtocol

end Qudit
