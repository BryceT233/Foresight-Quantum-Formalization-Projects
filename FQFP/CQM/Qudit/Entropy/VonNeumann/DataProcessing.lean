/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Composite
public import FQFP.CQM.Qudit.Entropy.DataProcessing
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Subadditivity

/-! # Local data processing for mutual information and conditional entropy -/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K L M : Qudit}

namespace QuantumChannel

/-- Independent local channels cannot increase mutual information. -/
theorem mutualInfo_map_tensor_le (Φ : QuantumChannel H K) (Ψ : QuantumChannel L M)
    (ρ : Density (H ⊗ L)) : ((Φ.tensor Ψ).map ρ).mutualInfo ≤ ρ.mutualInfo := by
  rw [← Density.relativeEntropyReal_tensor_marginals, ← ρ.relativeEntropyReal_tensor_marginals,
    partialTraceRight_map_tensor, partialTraceLeft_map_tensor, ← map_tensor]
  exact (Φ.tensor Ψ).relativeEntropyReal_map_le _ _ ρ.absolutelyContinuous_tensor_marginals

end QuantumChannel

namespace Density

open QuantumChannel

/-- Processing the conditioning register can only increase conditional entropy. -/
theorem conditionalEntropy_le_map_right {A B C : Qudit} (ρ : Density (A ⊗ B))
    (Φ : QuantumChannel B C) :
    ρ.conditionalEntropy ≤ (((QuantumChannel.id A).tensor Φ).map ρ).conditionalEntropy := by
  have h := mutualInfo_map_tensor_le (QuantumChannel.id A) Φ ρ
  rw [mutualInfo_eq_sub_conditionalEntropy, mutualInfo_eq_sub_conditionalEntropy,
    partialTraceRight_map_tensor, QuantumChannel.map_id] at h
  exact (sub_le_sub_iff_left _).mp h

end Density

end Qudit
