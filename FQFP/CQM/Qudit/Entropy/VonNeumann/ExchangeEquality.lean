/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Purification
public import FQFP.CQM.Qudit.Entropy.Holevo.Equality
public import FQFP.CQM.Qudit.Entropy.Holevo.Orthogonal
public import FQFP.CQM.Qudit.Entropy.VonNeumann.ExchangeMixture

/-!
# Equality in the mixing bounds for entropy exchange

Equality depends only on how the positive-weight branches act on a purification
of the input. When the input has full support, the probe determines the entire
channel, so every mixture of distinct channels with positive weights is strict
at the lower bound. At the upper bound, a joint measurement recovers the label.
-/

public section

open CategoryTheory MonoidalCategory Convexity

namespace Qudit.QuantumChannel

variable {H K R : Qudit} {ι : Type*} [Fintype ι]
  (w : StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K) (ρ : Density H)

/-- Any purification can test equality, including for a singular input. The reference
is retained when comparing branch outputs. -/
theorem entropyExchange_mixture_eq_iff (ψ : UnitState (H ⊗ R))
    (hψ : (Density.pure ψ).partialTraceRight = ρ) :
    (mixtureOfDistribution w Φ).entropyExchange ρ = ∑ i, w.weights i * (Φ i).entropyExchange ρ ↔
      ∀ i j, w.weights i ≠ 0 → w.weights j ≠ 0 →
        ((Φ i).tensor (id R)).map (Density.pure ψ) =
          ((Φ j).tensor (id R)).map (Density.pure ψ) := by
  simp_rw [fun Ψ : QuantumChannel H K => Ψ.entropyExchange_eq_of_purification ρ ψ hψ]
  rw [mixtureOfDistribution_tensor, mixtureOfDistribution_map]
  exact Ensemble.vonNeumannEntropy_mix_eq_sum_iff
    ⟨w, fun i => ((Φ i).tensor (id R)).map (Density.pure ψ)⟩

/-- The exchange gain equals the label entropy exactly when a joint measurement on
the channel output and the retained reference identifies every active branch. -/
theorem entropyExchange_mixture_eq_add_iff_perfect (ψ : UnitState (H ⊗ R))
    (hψ : (Density.pure ψ).partialTraceRight = ρ) :
    (mixtureOfDistribution w Φ).entropyExchange ρ =
      (∑ i, w.weights i * (Φ i).entropyExchange ρ) + w.shannonEntropy ↔
      ∃ M : POVM (K ⊗ R) ι, ∀ i, w.weights i ≠ 0 →
        M.probability (((Φ i).tensor (id R)).map (Density.pure ψ)) i = 1 := by
  simp_rw [fun Ψ : QuantumChannel H K => Ψ.entropyExchange_eq_of_purification ρ ψ hψ]
  rw [mixtureOfDistribution_tensor, mixtureOfDistribution_map, add_comm, ← sub_eq_iff_eq_add]
  exact Ensemble.holevoChi_eq_shannonEntropy_iff_perfect
    ⟨w, fun i => ((Φ i).tensor (id R)).map (Density.pure ψ)⟩

/-- For a full-support input, equality forces the channels themselves to coincide
on every branch of positive weight. -/
theorem entropyExchange_mixture_eq_iff_of_isStrictlyPositive (hρ : IsStrictlyPositive ρ.op) :
    (mixtureOfDistribution w Φ).entropyExchange ρ = ∑ i, w.weights i * (Φ i).entropyExchange ρ ↔
      ∀ i j, w.weights i ≠ 0 → w.weights j ≠ 0 → Φ i = Φ j := by
  rw [entropyExchange_mixture_eq_iff w Φ ρ ρ.purify ρ.partialTraceRight_pure_purify]
  constructor
  · intro h i j hi hj
    exact ext_map_purification ρ.purify (by rwa [Density.partialTraceRight_pure_purify])
      (h i j hi hj)
  · intro h i j hi hj
    rw [h i j hi hj]

/-- Every interior binary mixture of distinct channels strictly increases exchange
entropy over the weighted mean when tested on a full-support input. -/
theorem lt_entropyExchange_mix (hρ : IsStrictlyPositive ρ.op)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) {Ψ Ξ : QuantumChannel H K} (hne : Ψ ≠ Ξ) :
    p * Ψ.entropyExchange ρ + (1 - p) * Ξ.entropyExchange ρ <
      (mix p hp.le hp'.le Ψ Ξ).entropyExchange ρ := by
  refine lt_of_le_of_ne (le_entropyExchange_mix ρ p hp.le hp'.le Ψ Ξ) fun he => ?_
  have h := entropyExchange_mixture_eq_iff_of_isStrictlyPositive
    (.coin ⟨p, hp.le, hp'.le⟩) ![Ψ, Ξ] ρ hρ
  rw [mixtureOfDistribution_coin p hp.le hp'.le, Fin.sum_univ_two, StdSimplex.weights_coin_zero,
    StdSimplex.weights_coin_one] at h
  exact hne (h.mp he.symm 0 1 (by simpa using hp.ne') (by simpa using (sub_pos.mpr hp').ne'))

end Qudit.QuantumChannel
