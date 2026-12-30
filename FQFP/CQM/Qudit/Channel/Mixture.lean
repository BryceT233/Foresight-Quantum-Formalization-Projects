/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/EntropyExchangeConcave.lean
The construction channelMix and its laws sum_adjoint_mul_channelMix and krausSumₗ_channelMix
become mixtureOfDistribution and mixtureOfDistribution_map. We mix bundled channels directly
by summing superoperators with arbitrary finite weights. mixtureOfDistribution_tensor extends
entropyExchangeState_channelMix to any joint input and any second channel.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Mixing
public import FQFP.CQM.Qudit.Channel.RandomUnitary
public import FQFP.CQM.Qudit.Classical.Distribution

/-!
# Finite mixtures of quantum channels

A classical choice of channel acts affinely even on states entangled with another system.
The same construction includes binary mixing and random unitary channels.
-/

@[expose] public noncomputable section

open Convexity
open scoped ComplexOrder

namespace Qudit.QuantumChannel

variable {H K L M : Qudit} {ι : Type*} [Fintype ι]
  (w : StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K)

/-- Choose a channel according to a classical distribution and forget the label. -/
def mixtureOfDistribution : QuantumChannel H K where
  toSuperoperator := ∑ i, (w.weights i : ℂ) • (Φ i).toSuperoperator
  completelyPositive := by
    refine Superoperator.IsCompletelyPositive.sum _ _ fun i _ R A hA => ?_
    rw [← Superoperator.tensorBilinear_apply, LinearMap.map_smul₂, LinearMap.smul_apply]
    exact ((Φ i).completelyPositive R A hA).smul_of_nonneg (by exact_mod_cast w.weights_nonneg i)
  tracePreserving := by
    intro A
    rw [LinearMap.sum_apply, Operator.trace, map_sum]
    simp only [LinearMap.smul_apply, map_smul]
    change ∑ i, (w.weights i : ℂ) • ((Φ i).toSuperoperator A).trace = A.trace
    simp only [fun i => (Φ i).tracePreserving A, ← Finset.sum_smul,
      ← Complex.ofReal_sum, w.total_of_fintype, Complex.ofReal_one, one_smul]

/-- Channel selection gives the corresponding mixture of output states. -/
theorem mixtureOfDistribution_map (ρ : Density H) :
    (mixtureOfDistribution w Φ).map ρ =
      Density.mixtureOfDistribution w (fun i => (Φ i).map ρ) :=
  Density.ext (LinearMap.sum_apply _ _ _)

/-- The choice can be made before or after adjoining an independent channel. -/
theorem mixtureOfDistribution_tensor (Ψ : QuantumChannel L M) :
    (mixtureOfDistribution w Φ).tensor Ψ =
      mixtureOfDistribution w (fun i => (Φ i).tensor Ψ) := by
  apply QuantumChannel.ext
  change Superoperator.tensor (∑ i, (w.weights i : ℂ) • (Φ i).toSuperoperator)
    Ψ.toSuperoperator = _
  rw [Superoperator.tensor_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Superoperator.tensorBilinear_apply, LinearMap.map_smul₂]
  rfl

/-- A binary distribution recovers the binary channel mixture, also at the endpoints. -/
theorem mixtureOfDistribution_coin (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (Ψ Ξ : QuantumChannel H K) :
    mixtureOfDistribution (.coin ⟨p, hp₀, hp₁⟩) ![Ψ, Ξ] = mix p hp₀ hp₁ Ψ Ξ := by
  apply QuantumChannel.ext
  simp only [mixtureOfDistribution, Fin.sum_univ_two, StdSimplex.weights_coin_zero,
    StdSimplex.weights_coin_one, Matrix.cons_val_zero, Matrix.cons_val_one, mix]

/-- The Kraus construction for random unitaries is a mixture of conjugation channels. -/
theorem randomUnitaryOfDistribution_eq_mixture (U : ι → unitary (Operator H)) :
    randomUnitaryOfDistribution w U = mixtureOfDistribution w (fun i => ofUnitary (U i)) :=
  QuantumChannel.ext (toSuperoperator_randomUnitaryOfDistribution w U)

end Qudit.QuantumChannel
