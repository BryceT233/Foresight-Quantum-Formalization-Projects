/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Degradation.IsometryRecovery
public import FQFP.CQM.Qudit.Error.FidelityChannel
import FQFP.CQM.Qudit.Channel.MeasurePrepare

/-!
# Extensions from a purification

A channel acting on the purifying system can realize any extension with the same
retained marginal. For different marginals it can attain their root fidelity.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit.QuantumChannel

variable {A B C : Qudit}

private lemma map_pure_tensor_isometry (v : UnitState (A ⊗ B)) (J : B ⟶ C) [IsIsometry J] :
    ((id A).tensor (ofIsometry J)).map (Density.pure v) = Density.pure (v.map (𝟙 A ⊗ₘ J)) := by
  rw [← ofIsometry_id, ← ofIsometry_tensor, map_ofIsometry, Density.map_pure]

/-- Local transition between purifications, allowing purifying registers of either size.
The channel on the second system attains at least the fidelity of the first marginals. -/
theorem exists_channel_fidelity_of_purifications (u : UnitState (A ⊗ B)) (v : UnitState (A ⊗ C)) :
    ∃ D : QuantumChannel B C,
      (Density.pure u).partialTraceRight.fidelity (Density.pure v).partialTraceRight ≤
        (((id A).tensor D).map (Density.pure u)).fidelity (Density.pure v) := by
  let ρ := (Density.pure u).partialTraceRight
  let σ := (Density.pure v).partialTraceRight
  rcases le_total (Module.finrank ℂ B.state) (Module.finrank ℂ C.state) with h | h
  · obtain ⟨w, hw, hf⟩ := σ.exists_purification_norm_inner_eq_fidelity ρ v rfl
      ((ρ.finrank_range_le_of_purification u rfl).trans h)
    obtain ⟨J, hJ, rfl⟩ := u.exists_isometry_of_partialTraceRight_eq w h hw.symm
    refine ⟨ofIsometry J, ?_⟩
    rw [map_pure_tensor_isometry, Density.fidelity_pure_pure, norm_inner_symm, hf,
      Density.fidelity_comm]
  · obtain ⟨w, hw, hf⟩ := ρ.exists_purification_norm_inner_eq_fidelity σ u rfl
      ((σ.finrank_range_le_of_purification v rfl).trans h)
    obtain ⟨J, hJ, rfl⟩ := v.exists_isometry_of_partialTraceRight_eq w h hw.symm
    obtain ⟨D, hD⟩ := exists_leftInverse_ofIsometry J
      (replacement B (Density.pure v).partialTraceLeft)
    refine ⟨D, ?_⟩
    have hrec : ((id A).tensor D).map (Density.pure (v.map (𝟙 A ⊗ₘ J))) = Density.pure v := by
      rw [← map_pure_tensor_isometry, ← map_comp, ← tensor_comp, id_comp, hD, tensor_id_id, map_id]
    have hb := ((id A).tensor D).fidelity_le_map (Density.pure u) (Density.pure (v.map (𝟙 A ⊗ₘ J)))
    rwa [hrec, Density.fidelity_pure_pure, hf] at hb

/-- A pure shared input can approximate any extension of the target marginal by a channel
on the purifying register alone, with no loss in root fidelity. -/
theorem exists_channel_fidelity_of_extension (u : UnitState (A ⊗ B)) (τ : Density (A ⊗ C)) :
    ∃ D : QuantumChannel B C, (Density.pure u).partialTraceRight.fidelity τ.partialTraceRight ≤
      (((id A).tensor D).map (Density.pure u)).fidelity τ := by
  let U := (α_ A C (A ⊗ C)).hom
  let v := τ.purify.map U
  have hinv : (Density.pure v).map (α_ A C (A ⊗ C)).inv = Density.pure τ.purify := by
    rw [Density.map_pure]
    apply congrArg Density.pure
    exact Subtype.ext (congrArg (fun f => (Hom.hom f) τ.purify.val) (α_ A C (A ⊗ C)).hom_inv_id)
  have hpur := partialTraceRight_map_associator_inv (Density.pure v)
  rw [hinv, τ.partialTraceRight_pure_purify] at hpur
  have hm := congrArg Density.partialTraceRight hpur
  rw [partialTraceRight_map_tensor, map_id] at hm
  obtain ⟨D, hD⟩ := exists_channel_fidelity_of_purifications u v
  refine ⟨(partialTraceRight C (A ⊗ C)).comp D, ?_⟩
  rw [← hm] at hD
  have hc := ((id A).tensor (partialTraceRight C (A ⊗ C))).fidelity_le_map
    (((id A).tensor D).map (Density.pure u)) (Density.pure v)
  rw [← hpur, ← map_comp, ← tensor_comp, id_comp] at hc
  exact hD.trans hc

/-- Every extension of a marginal is obtained by a channel on the purifying system. -/
theorem exists_channel_of_extension (u : UnitState (A ⊗ B)) (τ : Density (A ⊗ C))
    (h : (Density.pure u).partialTraceRight = τ.partialTraceRight) :
    ∃ D : QuantumChannel B C, ((id A).tensor D).map (Density.pure u) = τ := by
  obtain ⟨D, hD⟩ := exists_channel_fidelity_of_extension u τ
  rw [h, Density.fidelity_self] at hD
  exact ⟨D, (Density.fidelity_eq_one_iff _ _).mp ((Density.fidelity_le_one _ _).antisymm hD)⟩

end Qudit.QuantumChannel
