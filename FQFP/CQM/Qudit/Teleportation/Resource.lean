/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch8/Problem8_2.lean
Adapt teleportationInducedState and teleportationInducedState_injective_of_recovers
to teleportationInduced and TeleportationRecovers.injective. FQFP instruments already
allow coarse graining. Use channels for TeleportationRecovers and compare resources
by fidelity after correction.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.KrausRefinement
public import FQFP.CQM.Qudit.Channel.Composite
public import FQFP.CQM.Qudit.Channel.MeasurePrepare
public import FQFP.CQM.Qudit.State.TensorPower
import FQFP.CQM.Qudit.Channel.Process.Tomography
import FQFP.CQM.Qudit.Error.FidelityChannel
public import FQFP.CQM.Qudit.Error.FidelityTensor
import FQFP.CQM.Qudit.ResourceTheory.LOCC

/-!
# Teleportation with an arbitrary shared state

Nielsen and Chuang, Problem 8.2, equation (8.189). Alice measures AB and may
keep an arbitrary output E. Bob receives C and the classical label. His
correction depends on the label alone. The stability bound compares the
unconditional outputs, since postselection can amplify errors.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {A B C E : Qudit} {ι : Type*} [Fintype ι]

/-- Supply a possibly mixed shared state and group Alice's two registers. -/
def teleportationSetup (A : Qudit) (σ : Density (B ⊗ C)) : QuantumChannel A ((A ⊗ B) ⊗ C) :=
  (QuantumChannel.ofIsometry (α_ A B C).inv).comp
    (((QuantumChannel.id A).tensor (QuantumChannel.replacement (𝟙_ Qudit) σ)).comp
      (QuantumChannel.ofIsometry (ρ_ A).inv))

/-- The input and the shared state are initially independent. -/
lemma teleportationSetup_map (ρ : Density A) (σ : Density (B ⊗ C)) :
    (teleportationSetup A σ).map ρ = (ρ.tensor σ).map (α_ A B C).inv := by
  rw [teleportationSetup, QuantumChannel.map_comp, QuantumChannel.map_comp,
    QuantumChannel.map_ofIsometry, QuantumChannel.map_ofIsometry, ← ρ.tensorCopies_one_eq_map]
  change (((QuantumChannel.id A).tensor (QuantumChannel.replacement (𝟙_ Qudit) σ)).map
    (ρ.tensor Density.tensorUnit)).map _ = _
  rw [QuantumChannel.map_tensor, QuantumChannel.map_id, QuantumChannel.map_replacement]

variable (I : Instrument (A ⊗ B) E ι) (σ : Density (B ⊗ C))

/-- Induced instrument from the unknown input to Bob, before correction. -/
def teleportationInduced : Instrument A C ι :=
  ((I.tensorRight (QuantumChannel.id C)).postprocess fun _ =>
    QuantumChannel.partialTraceLeft E C).preprocess (teleportationSetup A σ)

/-- Merging Alice's private outcomes before transmission adds precisely the
corresponding unnormalized outputs for Bob, including zero-probability labels. -/
theorem teleportationInduced_coarseGrain {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ι → κ) :
    teleportationInduced (I.coarseGrain g) σ = (teleportationInduced I σ).coarseGrain g := by
  rw [teleportationInduced, Instrument.tensorRight_coarseGrain,
    Instrument.postprocess_coarseGrain, Instrument.preprocess_coarseGrain]
  rfl

/-- Bob sees exactly Alice's outcome law. -/
lemma probability_teleportationInduced (ρ : Density A) (i : ι) :
    (teleportationInduced I σ).probability ρ i =
      (I.tensorRight (QuantumChannel.id C)).probability
        ((ρ.tensor σ).map (α_ A B C).inv) i := by
  rw [teleportationInduced, Instrument.probability_preprocess, Instrument.probability_postprocess,
    teleportationSetup_map]

/-- The normalized branch is the marginal of the measured joint state on Bob's side. -/
lemma conditional_teleportationInduced (ρ : Density A) (i : ι)
    (hi : 0 < (I.tensorRight (QuantumChannel.id C)).probability
      ((ρ.tensor σ).map (α_ A B C).inv) i) :
    (teleportationInduced I σ).conditional ρ i
        (by rwa [probability_teleportationInduced]) =
      ((I.tensorRight (QuantumChannel.id C)).conditional
        ((ρ.tensor σ).map (α_ A B C).inv) i hi).partialTraceLeft := by
  have hp : 0 < (I.tensorRight (QuantumChannel.id C)).probability
      ((teleportationSetup A σ).map ρ) i := by rwa [teleportationSetup_map]
  refine ((I.tensorRight (QuantumChannel.id C)).conditional_postprocess
    (fun _ => QuantumChannel.partialTraceLeft E C) _ i hp).trans ?_
  simp only [QuantumChannel.map_partialTraceLeft, teleportationSetup_map]

/-- A fixed correction must recover every input on which the outcome is possible. -/
def TeleportationRecovers (i : ι) (R : QuantumChannel C A) : Prop :=
  ∀ (ρ : Density A) (hi : 0 < (teleportationInduced I σ).probability ρ i),
    R.map ((teleportationInduced I σ).conditional ρ i hi) = ρ

/-- A recoverable label cannot identify distinct possible inputs. -/
theorem TeleportationRecovers.injective {i : ι} {R : QuantumChannel C A}
    (h : TeleportationRecovers I σ i R) {ρ τ : Density A}
    (hp : 0 < (teleportationInduced I σ).probability ρ i)
    (hq : 0 < (teleportationInduced I σ).probability τ i)
    (he : (teleportationInduced I σ).conditional ρ i hp =
      (teleportationInduced I σ).conditional τ i hq) : ρ = τ :=
  (h ρ hp).symm.trans ((congrArg R.map he).trans (h τ hq))

variable (R : ι → QuantumChannel C A)

/-- Bob applies his correction and forgets the message. -/
def teleportationWithResource : QuantumChannel A A :=
  ((teleportationInduced I σ).postprocess R).toChannel

/-- Branchwise recovery gives the identity channel, including on entangled inputs. -/
theorem teleportationWithResource_eq_id
    (h : ∀ i, TeleportationRecovers I σ i (R i)) :
    teleportationWithResource I σ R = QuantumChannel.id A := by
  apply QuantumChannel.ext_map_pure
  intro v
  rw [QuantumChannel.map_id]
  apply Density.ext
  apply Instrument.map_mem_of_conditional _ _ (convex_singleton (Density.pure v).op)
  intro i hi
  rw [Instrument.probability_postprocess] at hi
  rw [Instrument.conditional_postprocess _ _ _ _ hi, h i _ hi]
  exact Set.mem_singleton _

/-- Changing only the resource decreases output quality by at most the resource
mismatch, expressed as a lower bound on root fidelity. -/
theorem fidelity_le_teleportationWithResource (τ : Density (B ⊗ C)) (ρ : Density A) :
    σ.fidelity τ ≤ ((teleportationWithResource I σ R).map ρ).fidelity
      ((teleportationWithResource I τ R).map ρ) := by
  let J := ((I.tensorRight (QuantumChannel.id C)).postprocess fun _ =>
    QuantumChannel.partialTraceLeft E C).postprocess R
  have he (ω : Density (B ⊗ C)) : teleportationWithResource I ω R =
      J.toChannel.comp (teleportationSetup A ω) :=
    J.toChannel_preprocess _
  rw [he, he, QuantumChannel.map_comp, QuantumChannel.map_comp, teleportationSetup_map,
    teleportationSetup_map, ← Density.fidelity_tensor_left σ τ ρ]
  exact ((QuantumChannel.ofIsometry (α_ A B C).inv).fidelity_le_map _ _).trans
    (J.toChannel.fidelity_le_map _ _)

end Qudit
