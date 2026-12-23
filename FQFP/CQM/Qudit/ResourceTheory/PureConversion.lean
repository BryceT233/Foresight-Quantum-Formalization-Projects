/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.PureConversionBound
public import FQFP.CQM.Qudit.ResourceTheory.LOCCEmbedding
public import FQFP.CQM.Qudit.State.Majorization
public import FQFP.CQM.Qudit.State.Composite.LocalUnitary
public import FQFP.CQM.Qudit.Measurement.RemotePreparation

/-!
# Deterministic local conversion of bipartite pure states

Nielsen's criterion for finite LOCC protocols. The necessity proof uses convex
spectral bounds at every node of the actual protocol. For sufficiency, Bob steers
a purification into a labelled ensemble of Alice-unitary images of the target.
Alice undoes the announced unitary. Local isometries handle different retained
dimensions without any full-rank assumption.
-/

public section

open scoped TauCeti.DaggerCategory

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {A B C D : Qudit}

namespace Density

/-- If Alice's input marginal is a mixture of unitary images of her output marginal,
Bob can prepare the corresponding joint ensemble and announce the unitary to undo. -/
theorem loccConvertible_of_majorize (ψ : UnitState (A ⊗ B)) (σ : Density (A ⊗ D))
    (h : (pure ψ).partialTraceRight.Majorize σ.partialTraceRight) :
    (pure ψ).LOCCConvertible σ := by
  obtain ⟨ι, _, p, U, hU, hp, hs, he⟩ := h.exists_mixture_map
  let τ (i : ι) := ((QuantumChannel.ofIsometry (U i)).tensor (QuantumChannel.id D)).map σ
  have hm : (pure ψ).partialTraceRight =
      mixture p hp hs (fun i => (τ i).partialTraceRight) := by
    simpa only [τ, QuantumChannel.partialTraceRight_map_tensor, QuantumChannel.map_ofIsometry]
      using he
  obtain ⟨I, hI⟩ := ψ.exists_instrument_of_marginal p hp hs τ hm
  let e := (Fintype.equivFin ι).symm
  refine ⟨.bobMeasure _ (I.reindex e) (fun i => .aliceUnitary (U (e i))† .terminal), ?_⟩
  intro i hi
  let J := I.tensorLeft (QuantumChannel.id A)
  have hc : J.conditional (pure ψ) (e i) hi = τ (e i) :=
    J.conditional_eq_of_branch_eq_smul _ _ _ (hI (e i))
  change ((QuantumChannel.ofIsometry (U (e i))†).tensor (QuantumChannel.id D)).map
    (J.conditional (pure ψ) (e i) hi) = σ
  rw [hc]
  unfold τ
  rw [← QuantumChannel.map_comp, ← QuantumChannel.tensor_comp, QuantumChannel.id_comp,
    ← QuantumChannel.ofIsometry_comp]
  simp only [IsIsometry.comp_dagger_eq_id, QuantumChannel.ofIsometry_id,
    QuantumChannel.tensor_id_id, QuantumChannel.map_id]

/-- Nielsen's criterion when the retained systems coincide. The purifying registers
may have different dimensions, and the protocol may use arbitrary intermediate systems. -/
theorem loccConvertible_pure_iff_majorize (ψ : UnitState (A ⊗ B)) (φ : UnitState (A ⊗ D)) :
    (pure ψ).LOCCConvertible (pure φ) ↔
      (pure ψ).partialTraceRight.Majorize (pure φ).partialTraceRight := by
  refine ⟨?_, loccConvertible_of_majorize ψ _⟩
  rintro ⟨P, hP⟩
  exact (majorize_iff_spectralExcess_le _ _).mpr fun _ ht => (hP.spectralExcess_le ht).1

private lemma excess_embedded (ψ : UnitState (A ⊗ B)) (f : A ⟶ C) [IsIsometry f]
    {t : ℝ} (ht : 0 ≤ t) :
    (pure (ψ.map (f ⊗ₘ 𝟙 B))).partialTraceRight.spectralExcess t =
      (pure ψ).partialTraceRight.spectralExcess t := by
  rw [← map_pure, ← QuantumChannel.map_ofIsometry, QuantumChannel.ofIsometry_tensor,
    QuantumChannel.partialTraceRight_map_tensor, QuantumChannel.map_ofIsometry,
    spectralExcess_map _ _ ht]

/-- Pure-state conversion on arbitrary local systems. The threshold formulation compares
the two spectra with zeros implicitly padded to a common dimension. -/
theorem loccConvertible_pure_iff_spectralExcess_le (ψ : UnitState (A ⊗ B))
    (φ : UnitState (C ⊗ D)) :
    (pure ψ).LOCCConvertible (pure φ) ↔ ∀ t : ℝ, 0 ≤ t →
      (pure ψ).partialTraceRight.spectralExcess t ≤
        (pure φ).partialTraceRight.spectralExcess t := by
  constructor
  · rintro ⟨P, hP⟩ t ht
    exact (hP.spectralExcess_le ht).1
  intro h
  let E := std (max (Module.finrank ℂ A.state) (Module.finrank ℂ C.state))
  let f : A ⟶ E := ofLinearIsometry (LinearIsometry.ofFinrankLE (by
    rw [finrank_std]
    exact le_max_left _ _))
  let g : C ⟶ E := ofLinearIsometry (LinearIsometry.ofFinrankLE (by
    rw [finrank_std]
    exact le_max_right _ _))
  refine ((pure ψ).loccConvertible_map_tensor f (𝟙 B)).trans
    (Density.LOCCConvertible.trans ?_ ((pure φ).loccConvertible_of_map_tensor g (𝟙 D)))
  rw [map_pure, map_pure, loccConvertible_pure_iff_majorize, majorize_iff_spectralExcess_le]
  intro t ht
  rw [excess_embedded _ _ ht, excess_embedded _ _ ht]
  exact h t ht

end Density

namespace UnitState

/-- The nonzero Schmidt weights give the spectral excess of the retained state. -/
theorem spectralExcess_eq_sum_schmidtCoefficient (ψ : UnitState (A ⊗ B)) {t : ℝ} (ht : 0 ≤ t) :
    (Density.pure ψ).partialTraceRight.spectralExcess t =
      ∑ i : ψ.SchmidtIndex, max (ψ.schmidtCoefficient i ^ 2 - t) 0 := by
  rw [Density.spectralExcess, Density.sum_eigenvalue_eq_sum_nonzeroEigenvalues _
    (fun x => max (x - t) 0) (by simp [ht]), ← ψ.map_sq_schmidtCoefficients]
  simp only [schmidtCoefficients, Multiset.map_map]
  rfl

/-- The input squared Schmidt coefficients must be majorized by those of the target.
At each nonnegative threshold compare the total excess, so unequal ranks need no
choice of ordering or explicit padding. -/
theorem loccConvertible_iff_schmidt (ψ : UnitState (A ⊗ B)) (φ : UnitState (C ⊗ D)) :
    (Density.pure ψ).LOCCConvertible (Density.pure φ) ↔ ∀ t : ℝ, 0 ≤ t →
      (∑ i : ψ.SchmidtIndex, max (ψ.schmidtCoefficient i ^ 2 - t) 0) ≤
        ∑ i : φ.SchmidtIndex, max (φ.schmidtCoefficient i ^ 2 - t) 0 := by
  rw [Density.loccConvertible_pure_iff_spectralExcess_le]
  exact forall_congr' fun _ => forall_congr' fun ht => by
    rw [ψ.spectralExcess_eq_sum_schmidtCoefficient ht,
      φ.spectralExcess_eq_sum_schmidtCoefficient ht]

end UnitState

end Qudit
