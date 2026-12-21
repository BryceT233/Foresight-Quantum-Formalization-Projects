/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Adaptive
public import FQFP.CQM.Qudit.Measurement.Ensemble
import FQFP.CQM.Qudit.State.Pure

/-!
# Deterministic steps and postconditions for instruments

A channel can run before an instrument without introducing any new outcome.
A postcondition on all possible outcomes of an adaptive experiment can be checked
one step at a time, conditioning only on outcomes of strictly positive probability.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Qudit.Instrument

variable {H K L : Qudit} {ι : Type*} [Fintype ι]

/-- Regard a channel as an instrument with a single, certain outcome. -/
def ofChannel (Φ : QuantumChannel H K) : Instrument H K Unit where
  operation _ := Φ.toCPMap
  tracePreserving := by
    rw [Fintype.sum_unique]
    exact Φ.tracePreserving

/-- Forgetting the unique outcome recovers the original channel. -/
lemma toChannel_ofChannel (Φ : QuantumChannel H K) : (ofChannel Φ).toChannel = Φ := by
  apply QuantumChannel.ext
  exact Fintype.sum_unique (ofChannel Φ).branch

/-- A channel announces its unique outcome with probability one. -/
lemma probability_ofChannel (Φ : QuantumChannel H K) (ρ : Density H) (i : Unit) :
    (ofChannel Φ).probability ρ i = 1 :=
  congrArg Complex.re ((Φ.tracePreserving ρ.op).trans ρ.trace_one)

/-- The single conditional output is the ordinary channel output. -/
lemma conditional_ofChannel (Φ : QuantumChannel H K) (ρ : Density H) (i : Unit)
    (hi : 0 < (ofChannel Φ).probability ρ i) :
    (ofChannel Φ).conditional ρ i hi = Φ.map ρ :=
  conditional_eq_of_branch_eq_smul _ _ _ _ (a := 1) (one_smul ℂ _).symm

/-- Apply a channel to the input before running the instrument. -/
def preprocess (I : Instrument K L ι) (Φ : QuantumChannel H K) : Instrument H L ι :=
  ofCPMaps (fun i => Φ.toCPMap ≫ I.branchCPMap i)
    ((cpMapEquiv I).property.precomp ((CPQudit.isCausal_iff _).mpr Φ.tracePreserving))

/-- The selected branch runs after the input channel, even for an impossible outcome. -/
lemma branch_preprocess (I : Instrument K L ι) (Φ : QuantumChannel H K) (i : ι) :
    (I.preprocess Φ).branch i = I.branch i ∘ₗ Φ.toSuperoperator := rfl

/-- Forgetting the label after preprocessing composes the two channels. -/
lemma toChannel_preprocess (I : Instrument K L ι) (Φ : QuantumChannel H K) :
    (I.preprocess Φ).toChannel = I.toChannel.comp Φ := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro X
  change (∑ i, (I.preprocess Φ).branch i) X = (∑ i, I.branch i) (Φ.toSuperoperator X)
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- Preprocessing acts on the input of the probability law. -/
lemma probability_preprocess (I : Instrument K L ι) (Φ : QuantumChannel H K)
    (ρ : Density H) (i : ι) :
    (I.preprocess Φ).probability ρ i = I.probability (Φ.map ρ) i := rfl

/-- Conditioning after preprocessing is conditioning on the mapped state. -/
lemma conditional_preprocess (I : Instrument K L ι) (Φ : QuantumChannel H K)
    (ρ : Density H) (i : ι) (hi : 0 < I.probability (Φ.map ρ) i) :
    (I.preprocess Φ).conditional ρ i hi = I.conditional (Φ.map ρ) i hi := rfl

/-- If the unread output is pure, every possible conditional output is that same state. -/
lemma conditional_eq_of_map_eq_pure (I : Instrument H K ι) {ρ : Density H} {ψ : UnitState K}
    (h : I.toChannel.map ρ = Density.pure ψ) (i : ι) (hi : 0 < I.probability ρ i) :
    I.conditional ρ i hi = Density.pure ψ := by
  have he := (I.outputEnsemble ρ (Density.pure ψ)).state_eq_of_mix_eq_pure
    ((I.mix_outputEnsemble ρ _).trans h) i hi.ne'
  simpa only [outputEnsemble, Ensemble.ofWeights, dite_eq_left hi] using he

/-- A predicate holds after every possible full transcript exactly when each possible
first outcome leads to a continuation whose possible outputs all satisfy the predicate. -/
theorem forall_conditional_bindSigma_iff {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (I : Instrument H K ι) (J : (i : ι) → Instrument K L (κ i))
    (ρ : Density H) (R : Density L → Prop) :
    (∀ t (ht : 0 < (I.bindSigma J).probability ρ t), R ((I.bindSigma J).conditional ρ t ht)) ↔
      ∀ i (hi : 0 < I.probability ρ i) j
        (hj : 0 < (J i).probability (I.conditional ρ i hi) j),
        R ((J i).conditional (I.conditional ρ i hi) j hj) := by
  constructor
  · intro h i hi j hj
    have ht := (I.probability_bindSigma_pos_iff J ρ i j hi).mpr hj
    exact (I.conditional_bindSigma J ρ i j ht) ▸ h ⟨i, j⟩ ht
  · rintro h ⟨i, j⟩ ht
    rw [I.conditional_bindSigma J ρ i j ht]
    exact h i _ j _

end Qudit.Instrument
