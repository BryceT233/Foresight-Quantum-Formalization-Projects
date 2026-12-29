/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch11/Theorem11_10.lean: State.vonNeumannEntropy_mix_le' becomes
Ensemble.vonNeumannEntropy_mix_le. We prove it by data processing from a classical
label register. Ensemble.holevoChi_eq_shannonEntropy_of_perfect gives the sufficient
direction of State.vonNeumannEntropy_mix_eq_iff_orthogonal from
AxQM/Postulates/API/EntropyMixtureReverse.lean using a perfect decoder on the support.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Holevo
public import FQFP.CQM.Qudit.Channel.MeasurePrepare

/-! # Entropy of mixing and the information in the label

Preparing states from orthogonal labels cannot increase the Holevo information.
When a measurement recovers each positive-weight label, the reverse channel gives
equality. Entropies are in nats, with no rank assumptions on the states.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- A certain measurement outcome makes the preparation channel deterministic. -/
theorem POVM.map_measurePrepare_of_probability_eq_one (M : POVM H ι) (σ : ι → Density K)
    {ρ : Density H} {i : ι} (h : M.probability ρ i = 1) :
    (M.measurePrepare σ).map ρ = σ i := by
  classical
  have he (j : ι) : (if i = j then (1 : ℝ) else 0) ≤ M.probability ρ j := by
    split
    · subst j
      exact h.ge
    · exact M.probability_nonneg ρ j
  have hs : (∑ j, if i = j then (1 : ℝ) else 0) = ∑ j, M.probability ρ j := by
    simp [M.sum_probability]
  rw [Finset.sum_eq_sum_iff_of_le fun j _ => he j] at hs
  apply Density.ext
  simp [QuantumChannel.op_map, measurePrepare_apply, ← M.probability_eq_trace,
    fun j => (hs j (Finset.mem_univ _)).symm]

namespace Ensemble

/-- The Holevo information of orthogonal pure labels is their Shannon entropy. -/
lemma holevoChi_ofBasis (b : OrthonormalBasis ι ℂ H.state) (p : Convexity.StdSimplex ℝ ι) :
    (ofPure p (UnitState.ofBasis b)).holevoChi = p.shannonEntropy := by
  rw [holevoChi, Density.vonNeumannEntropy_mix_ofBasis]
  simp [ofPure, Density.vonNeumannEntropy_pure]

/-- The classical label entropy bounds the Holevo information of arbitrary mixed states. -/
theorem holevoChi_le_shannonEntropy (e : Ensemble H ι) :
    e.holevoChi ≤ e.distribution.shannonEntropy := by
  classical
  let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  let Φ := (POVM.ofBasis b).measurePrepare e.state
  have he : (ofPure e.distribution (UnitState.ofBasis b)).map Φ = e := by
    apply congrArg (Ensemble.mk e.distribution)
    funext i
    exact (POVM.ofBasis b).map_measurePrepare_of_probability_eq_one e.state
      (ρ := Density.pure (UnitState.ofBasis b i)) (i := i)
      (by simp [POVM.probability_ofBasis_ofBasis])
  have h := (ofPure e.distribution (UnitState.ofBasis b)).holevoChi_map_le Φ
  rwa [he, holevoChi_ofBasis] at h

/-- Nielsen and Chuang, Theorem 11.10, Eq. (11.87), including zero weights. -/
theorem vonNeumannEntropy_mix_le (e : Ensemble H ι) :
    e.mix.vonNeumannEntropy ≤
      (∑ i, e.weight i * (e.state i).vonNeumannEntropy) + e.distribution.shannonEntropy :=
  sub_le_iff_le_add'.mp e.holevoChi_le_shannonEntropy

/-- A measurement recovering the label almost surely saturates the mixing bound. -/
theorem holevoChi_eq_shannonEntropy_of_perfect (e : Ensemble H ι) (M : POVM H ι)
    (h : ∀ i, e.weight i ≠ 0 → M.probability (e.state i) i = 1) :
    e.holevoChi = e.distribution.shannonEntropy := by
  let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  let f := ofPure e.distribution (UnitState.ofBasis b)
  let Φ := M.measurePrepare f.state
  have he (i : ι) (hi : e.weight i ≠ 0) : (e.map Φ).state i = f.state i :=
    M.map_measurePrepare_of_probability_eq_one f.state (h i hi)
  have hm : (e.map Φ).mix = f.mix := by
    apply Density.ext
    rw [op_mix, op_mix]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (e.weight i : ℂ) • _ = (e.weight i : ℂ) • _
    by_cases hi : e.weight i = 0
    · simp [hi]
    · rw [he i hi]
  refine le_antisymm e.holevoChi_le_shannonEntropy ?_
  rw [← holevoChi_ofBasis b e.distribution]
  refine le_trans (le_of_eq ?_) (e.holevoChi_map_le Φ)
  rw [holevoChi, holevoChi, hm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change e.weight i * _ = e.weight i * _
  by_cases hi : e.weight i = 0
  · simp [hi]
  · rw [he i hi]

/-- Mixing increases conditional entropy by at most the entropy of the label. -/
theorem conditionalEntropy_mix_le (e : Ensemble (H ⊗ K) ι) :
    e.mix.conditionalEntropy ≤
      (∑ i, e.weight i * (e.state i).conditionalEntropy) + e.distribution.shannonEntropy := by
  have h := (e.map (QuantumChannel.partialTraceLeft H K)).holevoChi_nonneg
  simp only [holevoChi, mix_map, QuantumChannel.map_partialTraceLeft] at h
  change 0 ≤ e.mix.partialTraceLeft.vonNeumannEntropy -
    ∑ i, e.weight i * (e.state i).partialTraceLeft.vonNeumannEntropy at h
  simp only [Density.conditionalEntropy, mul_sub, Finset.sum_sub_distrib]
  linarith only [h, e.vonNeumannEntropy_mix_le]

end Ensemble

end Qudit
