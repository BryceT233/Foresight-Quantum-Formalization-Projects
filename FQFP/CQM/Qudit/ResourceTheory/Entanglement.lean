/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.LOCCPreparation
public import FQFP.CQM.Qudit.ResourceTheory.LOCCSeparable
public import FQFP.CQM.Qudit.ResourceTheory.RelativeEntropy
public import FQFP.CQM.Qudit.State.ConvexRoof.Attainment

/-!
# Entanglement as a resource

Separable states form a closed convex free set. Closedness follows from a compact
family of pure decompositions of bounded size, at zero average entanglement cost.
The induced relative entropy and robustness cannot increase under an LOCC channel.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped NNReal

namespace Qudit

variable {A B C D : Qudit}

namespace Density

/-- Separable states are exactly the states that can be prepared from two empty
registers by finite LOCC when the transcript is discarded. -/
theorem isSeparable_iff_exists_LOCC_preparation (ρ : Density (A ⊗ B)) :
    ρ.IsSeparable ↔ ∃ P : LOCCProtocol (𝟙_ Qudit) (𝟙_ Qudit) A B,
      P.toChannel.map (tensorUnit.tensor tensorUnit) = ρ := by
  refine ⟨IsSeparable.exists_LOCC_preparation, ?_⟩
  rintro ⟨P, rfl⟩
  exact P.isSeparable_map (isSeparable_tensor _ _)

/-- Separable states are closed in trace distance, including at the boundary of the
state space. -/
theorem isClosed_setOf_isSeparable :
    IsClosed {ρ : Density (A ⊗ B) | ρ.IsSeparable} := by
  let f (v : UnitState (A ⊗ B)) := (pure v).partialTraceRight.vonNeumannEntropy
  have hf : Continuous f := by
    unfold f
    simp_rw [← QuantumChannel.map_partialTraceRight]
    fun_prop
  have h : {ρ : Density (A ⊗ B) | ρ.IsSeparable} =
      (fun ρ => (ρ, 0)) ⁻¹' Ensemble.pureCostPairs f := by
    ext ρ
    constructor
    · intro hρ
      obtain ⟨ι, _, w, v, hc, he, hv⟩ := ρ.exists_entanglementOfFormation_eq
      rw [entanglementOfFormation_eq_zero_of_isSeparable hρ, NNReal.coe_zero] at hv
      exact ⟨ι, inferInstance, w, v, hc, Prod.ext he hv.symm⟩
    · rintro ⟨ι, _, w, v, _, he⟩
      have hmix : (Ensemble.ofPure w v).mix = ρ := congrArg Prod.fst he
      have hc : ∑ i, w.weights i * f (v i) = 0 := congrArg Prod.snd he
      rw [Set.mem_ofPred, ← hmix, ← entanglementOfFormation_eq_zero_iff]
      apply le_antisymm _ zero_le
      apply (convexRoof_le_averageCost w v _).trans
      exact hc.le
  rw [h]
  exact (Ensemble.isCompact_pureCostPairs hf).isClosed.preimage
    (continuous_id.prodMk continuous_const)

/-- Convexity at the operator level allows the resource interface to take mixtures. -/
theorem convex_op_isSeparable :
    Convex ℝ (Density.op '' {ρ : Density (A ⊗ B) | ρ.IsSeparable}) := by
  rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨σ, hσ, rfl⟩ a b ha hb hab
  have ha' : a ≤ 1 := by linarith
  obtain rfl : b = 1 - a := by linarith
  exact ⟨_, IsSeparable.mix hρ hσ a ha ha', Density.op_mix a ha ha' ρ σ⟩

end Density

namespace FreeStateSet

/-- The free states of bipartite entanglement theory. A product of maximally mixed
states supplies a free state of full support. -/
def separable (A B : Qudit) [Nontrivial A.state] [Nontrivial B.state] :
    FreeStateSet (A ⊗ B) where
  carrier := {ρ | ρ.IsSeparable}
  isClosed := Density.isClosed_setOf_isSeparable
  convex := Density.convex_op_isSeparable
  exists_strictlyPositive := by
    have hA := (Module.finrank_pos (R := ℂ) (M := A.state)).ne'
    have hB := (Module.finrank_pos (R := ℂ) (M := B.state)).ne'
    refine ⟨_, Density.isSeparable_tensor (Density.maximallyMixed A hA)
      (Density.maximallyMixed B hB), (Density.isStrictlyPositive_tensor_iff _ _).mpr ?_⟩
    exact ⟨Density.isStrictlyPositive_maximallyMixed A hA,
      Density.isStrictlyPositive_maximallyMixed B hB⟩

/-- A channel preserving the free sets carries every feasible noise mixture to a
feasible one with the same noise ratio. -/
theorem globalRobustness_map_le (F : FreeStateSet A) (G : FreeStateSet B)
    (Φ : QuantumChannel A B) (hΦ : Set.MapsTo Φ.map (F : Set (Density A)) (G : Set (Density B)))
    (ρ : Density A) : G.globalRobustness (Φ.map ρ) ≤ F.globalRobustness ρ := by
  unfold globalRobustness
  obtain ⟨s, τ, hτ⟩ := F.exists_mix_mem ρ
  refine le_csInf ⟨s, τ, hτ⟩ ?_
  rintro t ⟨σ, hσ⟩
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨Φ.map σ, (Φ.map_mix _ _ _ _ _ ▸ hΦ hσ)⟩

end FreeStateSet

namespace Density

/-- The free set is available whenever a bipartite input state is supplied. -/
def separableSet (ρ : Density (A ⊗ B)) : FreeStateSet (A ⊗ B) :=
  letI := ρ.partialTraceRight.nontrivialState
  letI := ρ.partialTraceLeft.nontrivialState
  FreeStateSet.separable A B

lemma mem_separableSet_iff (ρ σ : Density (A ⊗ B)) : σ ∈ ρ.separableSet ↔ σ.IsSeparable :=
  Iff.rfl

/-- Relative entropy of entanglement, in nats. -/
def relativeEntropyEntanglement (ρ : Density (A ⊗ B)) : ℝ≥0 :=
  ρ.separableSet.relativeEntropy ρ

/-- The minimum relative entropy vanishes exactly for separable states. -/
theorem relativeEntropyEntanglement_eq_zero_iff (ρ : Density (A ⊗ B)) :
    ρ.relativeEntropyEntanglement = 0 ↔ ρ.IsSeparable :=
  ρ.separableSet.relativeEntropy_eq_zero_iff ρ

/-- The minimum is attained by a separable alternative. -/
theorem exists_relativeEntropyEntanglement_eq (ρ : Density (A ⊗ B)) :
    ∃ σ : Density (A ⊗ B), σ.IsSeparable ∧ ρ.relativeEntropy σ = ρ.relativeEntropyEntanglement :=
  ρ.separableSet.exists_relativeEntropy_eq ρ

/-- Least ratio of arbitrary noise needed to render a state separable. -/
def entanglementRobustness (ρ : Density (A ⊗ B)) : ℝ≥0 :=
  ρ.separableSet.globalRobustness ρ

end Density

namespace LOCCProtocol

/-- Relative entropy of entanglement cannot increase when the transcript is discarded. -/
theorem relativeEntropyEntanglement_map_le (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B)) :
    (P.toChannel.map ρ).relativeEntropyEntanglement ≤ ρ.relativeEntropyEntanglement :=
  ρ.separableSet.relativeEntropy_map_le (P.toChannel.map ρ).separableSet P.toChannel
    (fun _ => P.isSeparable_map) ρ

/-- LOCC does not increase global robustness of entanglement. -/
theorem entanglementRobustness_map_le (P : LOCCProtocol A B C D) (ρ : Density (A ⊗ B)) :
    (P.toChannel.map ρ).entanglementRobustness ≤ ρ.entanglementRobustness :=
  ρ.separableSet.globalRobustness_map_le (P.toChannel.map ρ).separableSet P.toChannel
    (fun _ => P.isSeparable_map) ρ

variable {P : LOCCProtocol A B C D} {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)}

/-- Relative entropy of entanglement bounds deterministic transformations. -/
theorem Transforms.relativeEntropyEntanglement_le (h : P.Transforms ρ σ) :
    σ.relativeEntropyEntanglement ≤ ρ.relativeEntropyEntanglement :=
  h.map_eq ▸ P.relativeEntropyEntanglement_map_le ρ

/-- Global robustness bounds deterministic transformations. -/
theorem Transforms.entanglementRobustness_le (h : P.Transforms ρ σ) :
    σ.entanglementRobustness ≤ ρ.entanglementRobustness :=
  h.map_eq ▸ P.entanglementRobustness_map_le ρ

end LOCCProtocol

/-- A necessary resource inequality for exact state conversion. -/
theorem Density.LOCCConvertible.relativeEntropyEntanglement_le
    {ρ : Density (A ⊗ B)} {σ : Density (C ⊗ D)} (h : ρ.LOCCConvertible σ) :
    σ.relativeEntropyEntanglement ≤ ρ.relativeEntropyEntanglement := by
  obtain ⟨_, hp⟩ := h
  exact hp.relativeEntropyEntanglement_le

end Qudit
