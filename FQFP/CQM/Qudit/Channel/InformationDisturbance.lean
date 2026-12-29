/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Proposition12_18.lean: ancilla_eq_of_undisturbed_probe becomes
QuantumChannel.probe_eq_of_map_tensor and partialTraceLeft_eq_of_undisturbed.
The cancellation argument uses root fidelity in place of vector overlaps.
We derive factorization from pure signal marginals for arbitrary output channels.
The contrapositive informationGain_implies_disturbance is specialized to observed
probabilities in Instrument.disturbed_of_probability_ne.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.BuresAngle
public import FQFP.CQM.Qudit.Measurement.ClassicalRegister
import FQFP.CQM.Qudit.Entropy.VonNeumann.ArakiLieb

/-!
# Information gain and disturbance

Nielsen and Chuang, Proposition 12.18. We compare the reduced probe states of a channel
with signal and probe outputs. Positive fidelity rules out perfect distinguishability.
For mixed signals the product hypothesis matters. For pure signals the unchanged marginal
alone forces the product form, even when the joint output is mixed.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K : Qudit}

/-- A pure left marginal precludes all correlations with the right system. -/
theorem Density.eq_tensor_of_isPure_partialTraceRight (ω : Density (H ⊗ K))
    (h : ω.partialTraceRight.IsPure) :
    ω = ω.partialTraceRight.tensor ω.partialTraceLeft := by
  apply ω.vonNeumannEntropy_eq_add_marginals_iff.mp
  refine le_antisymm ω.vonNeumannEntropy_le_add_marginals ?_
  have hle := (abs_le.mp ω.abs_sub_marginal_entropy_le).1
  linarith only [hle, h.vonNeumannEntropy_eq_zero]

namespace QuantumChannel

/-- If the signal is returned unchanged and uncorrelated, positive input fidelity forces
the two probe states to agree. All four densities may be mixed. -/
theorem probe_eq_of_map_tensor (Φ : QuantumChannel H (H ⊗ K))
    {ρ σ : Density H} {τ υ : Density K} (h : 0 < ρ.fidelity σ)
    (hρ : Φ.map ρ = ρ.tensor τ) (hσ : Φ.map σ = σ.tensor υ) : τ = υ := by
  have hf := Φ.fidelity_le_map ρ σ
  rw [hρ, hσ, Density.fidelity_tensor] at hf
  exact (τ.fidelity_eq_one_iff υ).mp (le_antisymm (τ.fidelity_le_one υ)
    (le_of_mul_le_mul_left ((mul_one _).le.trans hf) h))

/-- The angular separation gained by ideal product targets must be paid for by
the sum of the actual output errors. No factorization of the outputs is assumed. -/
theorem probe_angle_gap_le (Φ : QuantumChannel H (H ⊗ K)) (ρ σ : Density H) (τ υ : Density K) :
    Real.arccos (ρ.fidelity σ * τ.fidelity υ) - ρ.buresAngle σ ≤
      (Φ.map ρ).buresAngle (ρ.tensor τ) + (Φ.map σ).buresAngle (σ.tensor υ) := by
  have h := Density.abs_buresAngle_sub_le (Φ.map ρ) (Φ.map σ) (ρ.tensor τ) (σ.tensor υ)
  rw [abs_sub_comm] at h
  rw [← Density.fidelity_tensor]
  exact (sub_le_sub_left (Φ.buresAngle_map_le ρ σ) _).trans ((le_abs_self _).trans h)

/-- A channel preserving both nonorthogonal pure signals in its first marginal
leaves exactly the same probe density in its second marginal. -/
theorem partialTraceLeft_eq_of_undisturbed (Φ : QuantumChannel H (H ⊗ K))
    {ρ σ : Density H} (hρ : ρ.IsPure) (hσ : σ.IsPure) (h : 0 < ρ.fidelity σ)
    (h₁ : (Φ.map ρ).partialTraceRight = ρ) (h₂ : (Φ.map σ).partialTraceRight = σ) :
    (Φ.map ρ).partialTraceLeft = (Φ.map σ).partialTraceLeft := by
  apply Φ.probe_eq_of_map_tensor h
  · simpa only [h₁] using (Φ.map ρ).eq_tensor_of_isPure_partialTraceRight (h₁.symm ▸ hρ)
  · simpa only [h₂] using (Φ.map σ).eq_tensor_of_isPure_partialTraceRight (h₂.symm ▸ hσ)

end QuantumChannel

namespace Instrument

variable {ι : Type*} [Fintype ι]

/-- Every outcome has the same probability on nonorthogonal pure inputs that are
preserved after discarding the classical record. -/
theorem probability_eq_of_undisturbed (I : Instrument H H ι)
    {ρ σ : Density H} (hρ : ρ.IsPure) (hσ : σ.IsPure) (h : 0 < ρ.fidelity σ)
    (h₁ : I.toChannel.map ρ = ρ) (h₂ : I.toChannel.map σ = σ) :
    I.probability ρ = I.probability σ := by
  let b := (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  have he := (I.record b).partialTraceLeft_eq_of_undisturbed hρ hσ h
    ((I.partialTraceRight_record b ρ).trans h₁) ((I.partialTraceRight_record b σ).trans h₂)
  rw [partialTraceLeft_record, partialTraceLeft_record] at he
  funext i
  rw [← I.probability_outcomeState b ρ i, ← I.probability_outcomeState b σ i, he]

/-- An outcome with different probabilities certifies disturbance of at least one signal. -/
theorem disturbed_of_probability_ne (I : Instrument H H ι)
    {ρ σ : Density H} (hρ : ρ.IsPure) (hσ : σ.IsPure) (h : 0 < ρ.fidelity σ)
    {i : ι} (hi : I.probability ρ i ≠ I.probability σ i) :
    I.toChannel.map ρ ≠ ρ ∨ I.toChannel.map σ ≠ σ := by
  by_contra! hn
  exact hi (congrFun (I.probability_eq_of_undisturbed hρ hσ h hn.1 hn.2) i)

end Instrument

end Qudit
