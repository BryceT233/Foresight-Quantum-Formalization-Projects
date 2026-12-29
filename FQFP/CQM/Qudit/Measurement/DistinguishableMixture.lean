/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.FidelityConcavity
public import FQFP.CQM.Qudit.Error.TraceDistanceMixture
public import FQFP.CQM.Qudit.Measurement.DiscriminationBound
import FQFP.CQM.Qudit.Error.MeasurementComparison

/-!
# Mixtures of perfectly distinguishable states

Suppose a single POVM reads every label with certainty. Preparing the corresponding
states and then measuring recovers any prior distribution. The bounds for preparation
and measurement therefore agree, even when the states themselves are mixed.
-/

public section

namespace Qudit.POVM

variable {H : Qudit} {ι : Type*} [Fintype ι] (M : POVM H ι) {ρ : ι → Density H}
    (h : ∀ i, M.probability (ρ i) i = 1)

include h

/-- Reading a perfectly distinguishable family recovers each prior weight. -/
theorem probability_mixture_of_perfect (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hps : ∑ i, p i = 1) (i : ι) :
    M.probability (Density.mixture p hp hps ρ) i = p i := by
  have hl (j : ι) : p j ≤ M.probability (Density.mixture p hp hps ρ) j := by
    rw [probability_mixture]
    exact (show p j = p j * M.probability (ρ j) j by rw [h, mul_one]).trans_le
      (Finset.single_le_sum (f := fun k => p k * M.probability (ρ k) j)
        (fun k _ => mul_nonneg (hp k) (M.probability_nonneg _ _)) (Finset.mem_univ j))
  have hs := hps.trans (M.sum_probability (Density.mixture p hp hps ρ)).symm
  rw [Finset.sum_eq_sum_iff_of_le fun j _ => hl j] at hs
  exact (hs i (Finset.mem_univ _)).symm

variable (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)

/-- The trace distance of two mixtures of the same perfectly distinguishable states
equals the total variation distance of the priors. -/
theorem traceDistance_mixture_of_perfect :
    (Density.mixture p hp hps ρ).traceDistance (Density.mixture q hq hqs ρ) =
      (∑ i, |p i - q i|) / 2 := by
  apply le_antisymm
  · simpa only [Density.traceDistance_self, mul_zero, Finset.sum_const_zero, add_zero] using
      Density.traceDistance_mixture_le p q hp hq hps hqs ρ ρ
  · simpa only [M.probability_mixture_of_perfect h] using
      M.sum_abs_probability_sub_div_two_le_traceDistance
        (Density.mixture p hp hps ρ) (Density.mixture q hq hqs ρ)

/-- Root fidelity of two mixtures of the same perfectly distinguishable states
equals the classical overlap of the priors. -/
theorem fidelity_mixture_of_perfect :
    (Density.mixture p hp hps ρ).fidelity (Density.mixture q hq hqs ρ) =
      ∑ i, Real.sqrt (p i * q i) := by
  apply le_antisymm
  · simpa only [M.probability_mixture_of_perfect h, Real.sqrt_mul (hp _)] using
      M.fidelity_le_sum_sqrt_probability (Density.mixture p hp hps ρ) (Density.mixture q hq hqs ρ)
  · simpa only [Density.fidelity_self, mul_one] using
      Density.sum_sqrt_mul_fidelity_le_fidelity_mixture p q hp hq hps hqs ρ ρ

end Qudit.POVM
