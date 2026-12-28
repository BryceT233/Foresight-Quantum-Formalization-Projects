/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Exercise12_15.lean
  State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange is strengthened
  to a bound on the absolute change in abs_sub_vonNeumannEntropy_le_entropyExchange.
  State.entropyExchangeComp_le_entropyExchange_add_entropyExchange,
  State.entropyExchange_le_entropyExchangeComp_add_entropyExchange and
  State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp
  become entropyExchange_triangle. Our entropyExchange_tensor_id keeps the original
  reference through the second operation using a lifted complementary dilation.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.VonNeumann.ArakiLieb

/-!
# Entropy exchange under composition

Nielsen and Chuang, Exercise 12.15. The channels may change dimension at both
stages. The second exchange is evaluated on the actual intermediate state.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit.QuantumChannel

variable {H K L R : Qudit}

/-- The magnitude of the change in system entropy is bounded by the entropy exchange. -/
theorem abs_sub_vonNeumannEntropy_le_entropyExchange (Φ : QuantumChannel H K) (ρ : Density H) :
    |(Φ.map ρ).vonNeumannEntropy - ρ.vonNeumannEntropy| ≤ Φ.entropyExchange ρ := by
  have h := ((Φ.tensor (id H)).map (Density.pure ρ.purify)).abs_sub_marginal_entropy_le
  rwa [entropy_reference_output, partialTraceRight_map_tensor,
    Density.partialTraceRight_pure_purify] at h

/-- An untouched reference does not change the environment entropy, even for
correlated inputs. -/
theorem entropyExchange_tensor_id (Φ : QuantumChannel H K) (ρ : Density (H ⊗ R)) :
    (Φ.tensor (id R)).entropyExchange ρ = Φ.entropyExchange ρ.partialTraceRight := by
  have h := (Φ.dilation.symm.liftDilation R).symm.entropyExchange_eq ρ
  rw [Dilation.complementary_symm, Dilation.complementary_liftDilation,
    Dilation.complementary_symm, map_comp, map_partialTraceRight] at h
  exact h.trans (Φ.dilation.entropyExchange_eq _).symm

/-- The entropy exchanges of two stages and of their composite form a triangle. -/
theorem entropyExchange_triangle (Φ : QuantumChannel H K) (Ψ : QuantumChannel K L)
    (ρ : Density H) :
    |Φ.entropyExchange ρ - Ψ.entropyExchange (Φ.map ρ)| ≤ (Ψ.comp Φ).entropyExchange ρ ∧
      (Ψ.comp Φ).entropyExchange ρ ≤ Φ.entropyExchange ρ + Ψ.entropyExchange (Φ.map ρ) := by
  let σ := (Φ.tensor (id H)).map (Density.pure ρ.purify)
  have he : (Ψ.tensor (id H)).entropyExchange σ = Ψ.entropyExchange (Φ.map ρ) := by
    rw [entropyExchange_tensor_id, partialTraceRight_map_tensor,
      Density.partialTraceRight_pure_purify]
  have hc : ((Ψ.tensor (id H)).map σ).vonNeumannEntropy = (Ψ.comp Φ).entropyExchange ρ := by
    unfold σ
    rw [← map_comp, ← tensor_comp, id_comp]
    rfl
  have h := (Ψ.tensor (id H)).abs_sub_vonNeumannEntropy_le_entropyExchange σ
  have h' := (Ψ.tensor (id H)).entropyExchange_le_add σ
  rw [he, hc, abs_le] at h
  rw [he, hc] at h'
  change |σ.vonNeumannEntropy - _| ≤ _ ∧ _ ≤ σ.vonNeumannEntropy + _
  rw [abs_le]
  exact ⟨⟨by linarith only [h'], by linarith only [h.1]⟩, by linarith only [h.2]⟩

end Qudit.QuantumChannel
