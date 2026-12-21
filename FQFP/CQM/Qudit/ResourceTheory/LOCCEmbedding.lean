/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCC
public import FQFP.CQM.Qudit.Measurement.Sequential
public import FQFP.CQM.Qudit.Channel.Composite
import FQFP.CQM.Qudit.Channel.Degradation.IsometryRecovery

/-!
# Local channels and reversible local embeddings

A pair of local channels needs no shared resource. Realizing each as an instrument
with one possible label gives a deterministic protocol. A local isometry can also
be undone on its image, using the original marginals as fallback states.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {A B C D : Qudit}

namespace LOCCProtocol

/-- Alice and Bob each apply a channel. Neither sends a nontrivial message. -/
def localChannels (Φ : QuantumChannel A C) (Ψ : QuantumChannel B D) : LOCCProtocol A B C D :=
  .aliceMeasure 1 ((Instrument.ofChannel Φ).reindex finOneEquiv) fun _ =>
    .bobMeasure 1 ((Instrument.ofChannel Ψ).reindex finOneEquiv) fun _ => .terminal

/-- The two local operations implement the product channel on every input, including
states entangled across the two systems. -/
theorem localChannels_transforms (Φ : QuantumChannel A C) (Ψ : QuantumChannel B D)
    (ρ : Density (A ⊗ B)) :
    (localChannels Φ Ψ).Transforms ρ ((Φ.tensor Ψ).map ρ) := by
  let L := Instrument.ofChannel (Φ.tensor (QuantumChannel.id B))
  let R := Instrument.ofChannel ((QuantumChannel.id C).tensor Ψ)
  intro i hi j hj
  change R.conditional (L.conditional ρ () hi) () hj = _
  erw [Instrument.conditional_ofChannel, Instrument.conditional_ofChannel,
    ← QuantumChannel.map_comp, ← QuantumChannel.tensor_comp, QuantumChannel.id_comp,
    QuantumChannel.comp_id]

end LOCCProtocol

namespace Density

/-- Independent local channels give a deterministic LOCC conversion. -/
theorem loccConvertible_tensor (ρ : Density (A ⊗ B)) (Φ : QuantumChannel A C)
    (Ψ : QuantumChannel B D) : ρ.LOCCConvertible ((Φ.tensor Ψ).map ρ) :=
  ⟨_, LOCCProtocol.localChannels_transforms Φ Ψ ρ⟩

/-- Local isometries give a deterministic LOCC conversion to the embedded state. -/
theorem loccConvertible_map_tensor (ρ : Density (A ⊗ B)) (f : A ⟶ C) (g : B ⟶ D)
    [IsIsometry f] [IsIsometry g] : ρ.LOCCConvertible (ρ.map (f ⊗ₘ g)) := by
  rw [← QuantumChannel.map_ofIsometry, QuantumChannel.ofIsometry_tensor]
  exact ρ.loccConvertible_tensor _ _

/-- The parties can recover a state embedded by local isometries without communication. -/
theorem loccConvertible_of_map_tensor (ρ : Density (A ⊗ B)) (f : A ⟶ C) (g : B ⟶ D)
    [IsIsometry f] [IsIsometry g] : (ρ.map (f ⊗ₘ g)).LOCCConvertible ρ := by
  obtain ⟨Φ, hΦ⟩ := QuantumChannel.exists_leftInverse_ofIsometry f
    (QuantumChannel.replacement C ρ.partialTraceRight)
  obtain ⟨Ψ, hΨ⟩ := QuantumChannel.exists_leftInverse_ofIsometry g
    (QuantumChannel.replacement D ρ.partialTraceLeft)
  have h := (ρ.map (f ⊗ₘ g)).loccConvertible_tensor Φ Ψ
  rwa [← QuantumChannel.map_ofIsometry, QuantumChannel.ofIsometry_tensor,
    ← QuantumChannel.map_comp, ← QuantumChannel.tensor_comp, hΦ, hΨ,
    QuantumChannel.tensor_id_id, QuantumChannel.map_id, ← QuantumChannel.ofIsometry_tensor,
    QuantumChannel.map_ofIsometry] at h

end Density

end Qudit
