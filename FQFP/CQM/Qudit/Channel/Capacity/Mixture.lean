/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Capacity.Direct
public import FQFP.CQM.Qudit.Entropy.VonNeumann.ExchangeMixture
import FQFP.CQM.Qudit.Error.UnitaryEvolution

/-!
# Quantum capacity of a channel mixture

The sender chooses one input state for all branches. A lower bound in qubits per
use follows by subtracting the entropy of the hidden choice from the average
coherent information in nats, then dividing by the natural logarithm of two.
-/

public section

open CategoryTheory DaggerCategory Convexity

namespace Qudit.QuantumChannel

variable {H K : Qudit} {ι : Type*} [Fintype ι] (w : StdSimplex ℝ ι)

/-- The receiver need not know which branch was used. -/
theorem le_quantumCapacity_mixture (Φ : ι → QuantumChannel H K) (ρ : Density H) :
    ((∑ i, w.weights i * (Φ i).coherentInfo ρ) - w.shannonEntropy) / Real.log 2 ≤
      (mixtureOfDistribution w Φ).quantumCapacity :=
  (div_le_div_of_nonneg_right (coherentInfo_mixture_bounds w Φ ρ).1 (by positivity)).trans
    ((mixtureOfDistribution w Φ).coherentInfo_div_log_two_le_quantumCapacity ρ)

/-- For random isometries, only the input entropy and the classical weights are needed. -/
theorem le_quantumCapacity_mixture_ofIsometry (V : ι → (H ⟶ K)) [∀ i, IsIsometry (V i)]
    (ρ : Density H) :
    (ρ.vonNeumannEntropy - w.shannonEntropy) / Real.log 2 ≤
      (mixtureOfDistribution w (fun i => ofIsometry (V i))).quantumCapacity := by
  simpa only [coherentInfo_ofIsometry, ← Finset.sum_mul, w.total_of_fintype, one_mul] using
    le_quantumCapacity_mixture w (fun i => ofIsometry (V i)) ρ

/-- A random unitary channel on a nonzero system has capacity at least log dimension
minus the Shannon entropy of the unitary choice, in bits. -/
theorem le_quantumCapacity_randomUnitary (U : ι → unitary (Operator H))
    (h : Module.finrank ℂ H.state ≠ 0) :
    (Real.log (Module.finrank ℂ H.state) - w.shannonEntropy) / Real.log 2 ≤
      (randomUnitaryOfDistribution w U).quantumCapacity := by
  rw [randomUnitaryOfDistribution_eq_mixture]
  have hQ := le_quantumCapacity_mixture_ofIsometry w (fun i => unitaryHom (U i))
    (Density.maximallyMixed H h)
  rw [Density.vonNeumannEntropy_maximallyMixed] at hQ
  exact hQ

end Qudit.QuantumChannel
