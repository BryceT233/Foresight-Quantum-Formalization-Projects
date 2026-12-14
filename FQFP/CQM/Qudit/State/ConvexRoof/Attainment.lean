/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Ensemble.Compact
public import FQFP.CQM.Qudit.Entropy.EntanglementOfFormation
public import FQFP.CQM.Qudit.Entropy.VonNeumann.ArakiLieb

/-! # Minimum-cost pure decompositions of a fixed state -/

public section

open CategoryTheory MonoidalCategory Convexity
open scoped NNReal

namespace Qudit.Density

variable {H K : Qudit}

/-- A cost continuous on unit vectors attains its convex roof at a bounded ensemble. -/
theorem exists_convexRoof_eq (ρ : Density H) (g : {σ : Density H // σ.IsPure} → ℝ≥0)
    (hg : Continuous (fun v : UnitState H => (g ⟨pure v, isPure_pure v⟩ : ℝ))) :
    ∃ (α : Type) (_ : Fintype α) (w : StdSimplex ℝ α) (v : α → UnitState H),
      Fintype.card α ≤ Module.finrank ℂ H.state ^ 2 ∧ (Ensemble.ofPure w v).mix = ρ ∧
      ρ.convexRoof g = Ensemble.averageCost w (fun i => g ⟨pure (v i), isPure_pure _⟩) := by
  let f (v : UnitState H) := (g ⟨pure v, isPure_pure v⟩ : ℝ)
  let S := Ensemble.pureCostPairs f ∩ {z | z.1 = ρ}
  have hc : IsCompact S :=
    (Ensemble.isCompact_pureCostPairs hg).inter_right (isClosed_eq continuous_fst continuous_const)
  have hn : S.Nonempty := by
    obtain ⟨s, w, hd, he, _⟩ := ρ.spectralEnsemble.exists_reduced (fun _ => 0)
    let v (i : s) := UnitState.ofBasis ρ.eigenbasis i.val
    exact ⟨_, ⟨s, inferInstance, w, v, by simpa using hd, rfl⟩, he.trans ρ.mix_spectralEnsemble⟩
  obtain ⟨z, ⟨⟨α, _, w, v, hd, rfl⟩, he⟩, hmin⟩ :=
    hc.exists_isMinOn hn continuous_snd.continuousOn
  change (Ensemble.ofPure w v).mix = ρ at he
  refine ⟨α, inferInstance, w, v, hd, he, le_antisymm ?_ ?_⟩
  · rw [← he]
    exact convexRoof_le_averageCost w v g
  · apply le_convexRoof_of_card_le
    intro β _ p u hp hu
    exact hmin (show ((Ensemble.ofPure p u).mix, ∑ i, p.weights i * f (u i)) ∈ S from
      ⟨⟨β, inferInstance, p, u, hp, rfl⟩, hu⟩)

/-- Entanglement of formation is a minimum over finite pure-state decompositions. -/
theorem exists_entanglementOfFormation_eq (ρ : Density (H ⊗ K)) :
    ∃ (α : Type) (_ : Fintype α) (w : StdSimplex ℝ α) (v : α → UnitState (H ⊗ K)),
      Fintype.card α ≤ Module.finrank ℂ (H ⊗ K).state ^ 2 ∧ (Ensemble.ofPure w v).mix = ρ ∧
      (ρ.entanglementOfFormation : ℝ) =
        ∑ i, w.weights i * (pure (v i)).partialTraceRight.vonNeumannEntropy := by
  have h : Continuous (fun v : UnitState (H ⊗ K) =>
      (pure v).partialTraceRight.vonNeumannEntropy) := by
    simp_rw [← QuantumChannel.map_partialTraceRight]
    fun_prop
  obtain ⟨α, _, w, v, hd, he, hm⟩ := ρ.exists_convexRoof_eq
    (fun σ => ⟨σ.val.partialTraceRight.vonNeumannEntropy,
      σ.val.partialTraceRight.vonNeumannEntropy_nonneg⟩) h
  exact ⟨α, inferInstance, w, v, hd, he, congrArg NNReal.toReal hm⟩

/-- Zero-weight labels impose no constraint on a separable mixture. -/
lemma isSeparable_mix_of_support {ι : Type*} [Fintype ι] (e : Ensemble (H ⊗ K) ι)
    (h : ∀ i, e.weight i ≠ 0 → (e.state i).IsSeparable) : e.mix.IsSeparable := by
  classical
  let s := Finset.univ.filter fun i => e.weight i ≠ 0
  have hw : ∑ i ∈ s, e.weight i = 1 := by
    unfold s
    rw [Finset.sum_filter_ne_zero, e.sum_weight]
  have hm : ∑ i ∈ s, e.weight i • (e.state i).op = e.mix.op := by
    rw [e.op_mix_real]
    refine Finset.sum_subset (Finset.subset_univ s) ?_
    intro i hi hn
    have hz : e.weight i = 0 := by simpa [s] using hn
    rw [hz, zero_smul]
  unfold IsSeparable
  rw [← hm]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => e.weight_nonneg i) hw
    (fun i hi => h i (Finset.mem_filter.mp hi).2)

/-- In finite dimensions the entanglement of formation vanishes exactly on
separable states. Attainment ensures every positive-weight term has zero cost. -/
theorem entanglementOfFormation_eq_zero_iff (ρ : Density (H ⊗ K)) :
    ρ.entanglementOfFormation = 0 ↔ ρ.IsSeparable := by
  refine ⟨fun hz => ?_, entanglementOfFormation_eq_zero_of_isSeparable⟩
  obtain ⟨ι, _, w, v, _, he, hc⟩ := ρ.exists_entanglementOfFormation_eq
  rw [hz, NNReal.coe_zero] at hc
  rw [← he]
  apply isSeparable_mix_of_support
  intro i hi
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (w.weights_nonneg j)
      (pure (v j)).partialTraceRight.vonNeumannEntropy_nonneg)).mp hc.symm i (Finset.mem_univ _)
  exact (isSeparable_pure_iff_isPure_partialTraceRight (v i)).mpr
    ((vonNeumannEntropy_eq_zero_iff _).mp ((mul_eq_zero.mp h).resolve_left hi))

end Qudit.Density
