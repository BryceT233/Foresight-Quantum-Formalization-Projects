/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Core/ChannelHolevoChi.lean: supremum over input ensembles.
AxQM/Core/ChannelHolevoChiPure.lean: spectral refinement of mixed codewords.
AxQM/Core/ChannelHolevoChiPureCard.lean: restriction to d² pure inputs.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Ensemble.SupportReduction
public import FQFP.CQM.Qudit.Entropy.Holevo.Measurement

/-! # Holevo information for channels between different systems -/

@[expose] public noncomputable section

open Convexity

namespace Qudit

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Ensemble

/-- Replace a classical label by a second, conditionally sampled label. -/
def flatten (w : StdSimplex ℝ ι) (f : ι → Ensemble H κ) : Ensemble H (ι × κ) :=
  ofWeights (fun ij => w.weights ij.1 * (f ij.1).weight ij.2)
    (fun ij => mul_nonneg (w.weights_nonneg _) ((f _).weight_nonneg _))
    (by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, w.total_of_fintype])
    (fun ij => (f ij.1).state ij.2)

lemma mix_flatten (w : StdSimplex ℝ ι) (f : ι → Ensemble H κ) :
    (flatten w f).mix = (Ensemble.mk w (fun i => (f i).mix)).mix := by
  apply Density.ext
  rw [op_mix_real, op_mix_real, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [op_mix_real, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul (w.weights i) ((f i).weight j) _

/-- Revealing the second label can only increase the Holevo information. -/
lemma holevoChi_le_flatten (w : StdSimplex ℝ ι) (f : ι → Ensemble H κ) :
    (Ensemble.mk w (fun i => (f i).mix)).holevoChi ≤ (flatten w f).holevoChi := by
  rw [holevoChi, holevoChi, mix_flatten, Fintype.sum_prod_type]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (sub_nonneg.mp (f i).holevoChi_nonneg)
    (w.weights_nonneg i)
  rw [Finset.mul_sum] at h
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ =>
    mul_assoc (w.weights i) ((f i).weight j) _)) h

lemma holevoChi_le_log_finrank (e : Ensemble H ι) :
    e.holevoChi ≤ Real.log (Module.finrank ℂ H.state) :=
  (sub_le_self _ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (e.weight_nonneg i) (e.state i).vonNeumannEntropy_nonneg)).trans
      e.mix.vonNeumannEntropy_le_log_finrank

end Ensemble

namespace QuantumChannel

variable (Φ : QuantumChannel H K)

/-- Every input ensemble admits a pure replacement with at most d² labels,
the same average input and at least as much output information. -/
theorem exists_pure_ensemble_card_le (e : Ensemble H ι) :
    ∃ (s : Finset (ι × Fin (Module.finrank ℂ H.state))) (w : StdSimplex ℝ s)
      (v : s → UnitState H), s.card ≤ Module.finrank ℂ H.state ^ 2 ∧
      (Ensemble.ofPure w v).mix = e.mix ∧
      (e.map Φ).holevoChi ≤ ((Ensemble.ofPure w v).map Φ).holevoChi := by
  let f (i : ι) := (e.state i).spectralEnsemble
  let a := Ensemble.flatten e.distribution f
  have ha : a.mix = e.mix := by
    simp only [a, Ensemble.mix_flatten, f, Density.mix_spectralEnsemble]
  have hb : (e.map Φ).holevoChi ≤ (a.map Φ).holevoChi := by
    have h := Ensemble.holevoChi_le_flatten e.distribution (fun i => (f i).map Φ)
    simp only [Ensemble.mix_map, f, Density.mix_spectralEnsemble] at h
    exact h
  obtain ⟨s, w, hc, hm, ht⟩ := a.exists_reduced
    (fun j => (Φ.map (a.state j)).vonNeumannEntropy)
  let v (i : s) := UnitState.ofBasis (e.state i.val.1).eigenbasis i.val.2
  have he : (Ensemble.ofPure w v).mix = a.mix := hm
  refine ⟨s, w, v, hc, he.trans ha, hb.trans ?_⟩
  rw [Ensemble.holevoChi, Ensemble.holevoChi, Ensemble.mix_map, Ensemble.mix_map, he]
  exact sub_le_sub_left ht _

/-- The single-use Holevo information, in nats. The input labels can be any finite type. -/
def holevoChi : ℝ :=
  sSup {x : ℝ | ∃ (α : Type) (_ : Fintype α) (e : Ensemble H α), (e.map Φ).holevoChi = x}

lemma holevoChi_nonneg : 0 ≤ Φ.holevoChi := by
  apply Real.sSup_nonneg
  rintro _ ⟨α, _, e, rfl⟩
  exact (e.map Φ).holevoChi_nonneg

lemma le_holevoChi {α : Type} [Fintype α] (e : Ensemble H α) :
    (e.map Φ).holevoChi ≤ Φ.holevoChi := by
  unfold holevoChi
  refine le_csSup ?_ ⟨α, inferInstance, e, rfl⟩
  refine ⟨Real.log (Module.finrank ℂ K.state), ?_⟩
  rintro _ ⟨β, _, a, rfl⟩
  exact (a.map Φ).holevoChi_le_log_finrank

/-- An operational upper bound for any finite encoder followed by any finite POVM. -/
theorem measuredMutualInfo_le {α : Type} [Fintype α] (e : Ensemble H α) (M : POVM K κ) :
    (e.map Φ).measuredMutualInfo M ≤ Φ.holevoChi :=
  ((e.map Φ).measuredMutualInfo_le_holevoChi M).trans (Φ.le_holevoChi e)

/-- Restricting the optimization to at most d² pure inputs leaves the supremum unchanged. -/
theorem holevoChi_eq_sSup_pure [Nontrivial H.state] :
    Φ.holevoChi = sSup {x : ℝ | ∃ (α : Type) (_ : Fintype α) (w : StdSimplex ℝ α)
      (v : α → UnitState H), Fintype.card α ≤ Module.finrank ℂ H.state ^ 2 ∧
        ((Ensemble.ofPure w v).map Φ).holevoChi = x} := by
  let ρ := Density.maximallyMixed H (Module.finrank_pos (R := ℂ)).ne'
  obtain ⟨s, w, v, hc, _, _⟩ := Φ.exists_pure_ensemble_card_le ρ.spectralEnsemble
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, _, inferInstance, ρ.spectralEnsemble, rfl⟩
    rintro _ ⟨α, _, e, rfl⟩
    obtain ⟨t, p, u, ht, _, hu⟩ := Φ.exists_pure_ensemble_card_le e
    refine hu.trans (le_csSup ?_ ⟨t, inferInstance, p, u, by simpa using ht, rfl⟩)
    refine ⟨Real.log (Module.finrank ℂ K.state), ?_⟩
    rintro _ ⟨β, _, q, z, _, rfl⟩
    exact ((Ensemble.ofPure q z).map Φ).holevoChi_le_log_finrank
  · apply csSup_le
    · exact ⟨_, s, inferInstance, w, v, by simpa using hc, rfl⟩
    rintro _ ⟨α, _, p, u, _, rfl⟩
    exact Φ.le_holevoChi _

end QuantumChannel
end Qudit
