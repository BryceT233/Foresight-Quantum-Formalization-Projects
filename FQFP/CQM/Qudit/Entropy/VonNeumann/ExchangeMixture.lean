/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/EntropyExchangeConcave.lean
and AxQM/NC/Ch12/Exercise12_13.lean: entropyExchange_channelMix_ge becomes
sum_entropyExchange_le_mixture. We retain the affine joint output argument, using
a purification and the Holevo information of a finite ensemble. The upper bound and
the coherent information bounds also use the classical label and data processing.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Mixture
public import FQFP.CQM.Qudit.Entropy.Holevo.Mixing
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Exchange

/-!
# Entropy exchange of a channel mixture

Nielsen and Chuang, Exercise 12.13, p. 563. For a fixed input, the gain in entropy
exchange is the Holevo information about the channel label in the joint output and
reference. Discarding the reference loses precisely the convexity gap of coherent
information. All quantities are in nats. Zero weights and singular states are allowed.
-/

public section

open CategoryTheory MonoidalCategory DaggerCategory Convexity

namespace Qudit.QuantumChannel

variable {H K : Qudit} {ι : Type*} [Fintype ι]
  (w : StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K) (ρ : Density H)

/-- The excess exchange entropy is exactly the joint output's information about the label. -/
theorem entropyExchange_mixture_sub_eq_holevoChi :
    (mixtureOfDistribution w Φ).entropyExchange ρ - ∑ i, w.weights i * (Φ i).entropyExchange ρ =
      (⟨w, fun i => ((Φ i).tensor (id H)).map (Density.pure ρ.purify)⟩ :
        Ensemble (K ⊗ H) ι).holevoChi := by
  rw [entropyExchange, mixtureOfDistribution_tensor, mixtureOfDistribution_map]
  rfl

/-- Entropy exchange is concave in the channel, including dimension-changing operations. -/
theorem sum_entropyExchange_le_mixture :
    ∑ i, w.weights i * (Φ i).entropyExchange ρ ≤
      (mixtureOfDistribution w Φ).entropyExchange ρ := by
  rw [← sub_nonneg, entropyExchange_mixture_sub_eq_holevoChi]
  exact Ensemble.holevoChi_nonneg _

/-- The extra entropy exchange cannot exceed the entropy of the channel choice. -/
theorem entropyExchange_mixture_le :
    (mixtureOfDistribution w Φ).entropyExchange ρ ≤
      (∑ i, w.weights i * (Φ i).entropyExchange ρ) + w.shannonEntropy := by
  rw [← sub_le_iff_le_add', entropyExchange_mixture_sub_eq_holevoChi]
  exact Ensemble.holevoChi_le_shannonEntropy _

/-- The coherent information loss is the difference of the joint and marginal Holevo
informations. Both ensembles use the same channel label. -/
theorem sum_coherentInfo_sub_mixture_eq :
    (∑ i, w.weights i * (Φ i).coherentInfo ρ) - (mixtureOfDistribution w Φ).coherentInfo ρ =
      (⟨w, fun i => ((Φ i).tensor (id H)).map (Density.pure ρ.purify)⟩ :
        Ensemble (K ⊗ H) ι).holevoChi -
      (⟨w, fun i => (Φ i).map ρ⟩ : Ensemble K ι).holevoChi := by
  rw [← entropyExchange_mixture_sub_eq_holevoChi]
  simp only [coherentInfo_eq_sub_entropyExchange, mul_sub, Finset.sum_sub_distrib,
    mixtureOfDistribution_map, Ensemble.holevoChi, Ensemble.mix, Ensemble.weight]
  ring

/-- Coherent information is convex in the channel. Forgetting the channel label costs
at most its Shannon entropy. -/
theorem coherentInfo_mixture_bounds :
    (∑ i, w.weights i * (Φ i).coherentInfo ρ) - w.shannonEntropy ≤
      (mixtureOfDistribution w Φ).coherentInfo ρ ∧
    (mixtureOfDistribution w Φ).coherentInfo ρ ≤ ∑ i, w.weights i * (Φ i).coherentInfo ρ := by
  let e : Ensemble (K ⊗ H) ι :=
    ⟨w, fun i => ((Φ i).tensor (id H)).map (Density.pure ρ.purify)⟩
  let f : Ensemble K ι := ⟨w, fun i => (Φ i).map ρ⟩
  have hm : e.map (partialTraceRight K H) = f := by
    refine Ensemble.ext rfl (funext fun i => ?_)
    simp only [e, f, Ensemble.map, map_partialTraceRight, partialTraceRight_map_tensor,
      Density.partialTraceRight_pure_purify]
  constructor
  · rw [sub_le_comm, sum_coherentInfo_sub_mixture_eq]
    exact (sub_le_self _ f.holevoChi_nonneg).trans e.holevoChi_le_shannonEntropy
  · rw [← sub_nonneg, sum_coherentInfo_sub_mixture_eq]
    have h := e.holevoChi_map_le (partialTraceRight K H)
    rw [hm] at h
    exact sub_nonneg.mpr h

/-- The original binary mixing inequality, including deterministic choices. -/
theorem le_entropyExchange_mix (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (Ψ Ξ : QuantumChannel H K) :
    p * Ψ.entropyExchange ρ + (1 - p) * Ξ.entropyExchange ρ ≤
      (mix p hp₀ hp₁ Ψ Ξ).entropyExchange ρ := by
  rw [← mixtureOfDistribution_coin]
  simpa only [Fin.sum_univ_two, StdSimplex.weights_coin_zero,
    StdSimplex.weights_coin_one, Matrix.cons_val_zero, Matrix.cons_val_one] using
    sum_entropyExchange_le_mixture (.coin ⟨p, hp₀, hp₁⟩) ![Ψ, Ξ] ρ

/-- An isometry preserves the purity of the joint input and reference. -/
theorem entropyExchange_ofIsometry (V : H ⟶ K) [IsIsometry V] :
    (ofIsometry V).entropyExchange ρ = 0 := by
  rw [entropyExchange, ← ofIsometry_id H, ← ofIsometry_tensor, map_ofIsometry,
    Density.map_pure, Density.vonNeumannEntropy_pure]

/-- Every isometric channel transmits the full input entropy. -/
theorem coherentInfo_ofIsometry (V : H ⟶ K) [IsIsometry V] :
    (ofIsometry V).coherentInfo ρ = ρ.vonNeumannEntropy := by
  rw [coherentInfo_eq_sub_entropyExchange, entropyExchange_ofIsometry, sub_zero,
    map_ofIsometry, Density.vonNeumannEntropy_map_isometry]

end Qudit.QuantumChannel
