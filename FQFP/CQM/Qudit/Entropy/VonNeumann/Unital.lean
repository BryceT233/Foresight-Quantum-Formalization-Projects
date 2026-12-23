/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.RandomUnitary
public import FQFP.CQM.Qudit.Entropy.Basic
import FQFP.CQM.Qudit.Entropy.DataProcessing

/-! # Entropy under unital channels and spectral majorization

For a unital channel data processing against the maximally mixed state gives
entropy monotonicity. Applying this to a random unitary realization also gives
Schur concavity and the unread projective measurement bound of Nielsen and Chuang,
Exercise 11.20. No logarithm of a singular input operator is needed.
-/

public section

namespace Qudit

variable {H : Qudit} {Φ : QuantumChannel H H}

/-- Unital channels cannot decrease von Neumann entropy. -/
theorem QuantumChannel.IsUnital.vonNeumannEntropy_le_map (h : Φ.IsUnital) (ρ : Density H) :
    ρ.vonNeumannEntropy ≤ (Φ.map ρ).vonNeumannEntropy := by
  have := ρ.nontrivialState
  have hn : Module.finrank ℂ H.state ≠ 0 := Module.finrank_pos.ne'
  have he := Φ.relativeEntropy_map_le ρ (Density.maximallyMixed H hn)
  rw [h.map_maximallyMixed hn, Density.relativeEntropy_maximallyMixed,
    Density.relativeEntropy_maximallyMixed,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ρ.vonNeumannEntropy_le_log_finrank)] at he
  linarith

/-- Schur concavity, with the more mixed state first in the majorization relation. -/
theorem Density.Majorize.vonNeumannEntropy_le {ρ σ : Density H} (h : ρ.Majorize σ) :
    σ.vonNeumannEntropy ≤ ρ.vonNeumannEntropy := by
  obtain ⟨Ψ, hΨ, rfl⟩ := (Density.majorize_iff_exists_isRandomUnitary ρ σ).mp h
  exact hΨ.isUnital.vonNeumannEntropy_le_map σ

/-- Ignoring a projective measurement outcome cannot decrease entropy, including
measurements with degenerate eigenspaces. -/
theorem POVM.vonNeumannEntropy_le_luders_toChannel_map {ι : Type*} [Fintype ι]
    (P : CategoryTheory.OrthogonalResolution H ι) (ρ : Density H) :
    ρ.vonNeumannEntropy ≤ ((ofOrthogonalResolution P).luders.toChannel.map ρ).vonNeumannEntropy :=
  (majorize_luders_toChannel_map P ρ).vonNeumannEntropy_le

end Qudit
