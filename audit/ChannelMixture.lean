/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.Capacity.Mixture

/-! # Check entropy and transmission rates when the channel choice is hidden -/

open CategoryTheory MonoidalCategory Qudit
open Qudit.QuantumChannel

namespace FQFP.Audit

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- Exercise 12.13 with independently chosen environments for the three operations. -/
theorem binaryExchange {E F G : Qudit} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (Φ Ψ : QuantumChannel H K) (ρ : Density H) (d : Φ.Dilation E) (e : Ψ.Dilation F)
    (f : (mix p hp hp' Φ Ψ).Dilation G) :
    p * (d.complementary.map ρ).vonNeumannEntropy +
      (1 - p) * (e.complementary.map ρ).vonNeumannEntropy ≤
        (f.complementary.map ρ).vonNeumannEntropy := by
  rw [← d.entropyExchange_eq, ← e.entropyExchange_eq, ← f.entropyExchange_eq]
  exact le_entropyExchange_mix ρ p hp hp' Φ Ψ

/-- Check the channel action even for correlated inputs and bound the gain in exchange
entropy by the expected negative logarithm of the label probability. -/
theorem finiteExchange {R : Qudit} (w : Convexity.StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K)
    (ρ : Density H) (τ : Density (H ⊗ R)) :
    let Ψ := mixtureOfDistribution w Φ
    let gain := Ψ.entropyExchange ρ - ∑ i, w.weights i * (Φ i).entropyExchange ρ
    (Ψ.tensor (.id R)).map τ = Density.mixtureOfDistribution w
      (fun i => ((Φ i).tensor (.id R)).map τ) ∧
    0 ≤ gain ∧ gain ≤ ∑ i, w.weights i * (-Real.log (w.weights i)) := by
  dsimp only
  rw [mixtureOfDistribution_tensor, mixtureOfDistribution_map,
    ← w.shannonEntropy_eq_sum_mul_neg_log]
  exact ⟨rfl, sub_nonneg.mpr (sum_entropyExchange_le_mixture w Φ ρ),
    sub_le_iff_le_add'.mpr (entropyExchange_mixture_le w Φ ρ)⟩

/-- The same input is used for every branch. Check the direction of the coherent
information loss and the capacity conversion from nats to qubits. -/
theorem channelChoiceRate (w : Convexity.StdSimplex ℝ ι) (Φ : ι → QuantumChannel H K)
    (ρ : Density H) :
    let Ψ := mixtureOfDistribution w Φ
    let avg := ∑ i, w.weights i * (Φ i).coherentInfo ρ
    0 ≤ avg - Ψ.coherentInfo ρ ∧ avg - Ψ.coherentInfo ρ ≤ w.shannonEntropy ∧
      avg - w.shannonEntropy ≤ Ψ.quantumCapacity * Real.log 2 := by
  obtain ⟨hl, hu⟩ := coherentInfo_mixture_bounds w Φ ρ
  exact ⟨sub_nonneg.mpr hu, sub_le_comm.mp hl,
    (div_le_iff₀ (by positivity : 0 < Real.log 2)).mp (le_quantumCapacity_mixture w Φ ρ)⟩

/-- A Kraus-weighted unitary selection has a rate bound depending only on the
input dimension and the classical distribution. -/
theorem randomUnitaryRate (w : Convexity.StdSimplex ℝ ι) (U : ι → unitary (Operator H))
    (h : Module.finrank ℂ H.state ≠ 0) :
    Real.log (Module.finrank ℂ H.state) ≤
      (randomUnitaryOfDistribution w U).quantumCapacity * Real.log 2 +
        ∑ i, w.weights i * (-Real.log (w.weights i)) := by
  rw [← w.shannonEntropy_eq_sum_mul_neg_log, ← sub_le_iff_le_add]
  exact (div_le_iff₀ (by positivity : 0 < Real.log 2)).mp (le_quantumCapacity_randomUnitary w U h)

end FQFP.Audit
