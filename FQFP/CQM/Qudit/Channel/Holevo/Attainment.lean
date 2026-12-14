/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Holevo
public import FQFP.CQM.Qudit.State.Ensemble.Compact

/-! # Attainment of channel Holevo information -/

public section

open Convexity

namespace Qudit.QuantumChannel

variable {H K : Qudit}

/-- A channel with nonzero input dimension has an optimal pure ensemble of
cardinality at most the square of the input dimension. -/
theorem exists_holevoChi_eq [Nontrivial H.state] (Φ : QuantumChannel H K) :
    ∃ (α : Type) (_ : Fintype α) (w : StdSimplex ℝ α) (v : α → UnitState H),
      Fintype.card α ≤ Module.finrank ℂ H.state ^ 2 ∧
      ((Ensemble.ofPure w v).map Φ).holevoChi = Φ.holevoChi := by
  let f (u : UnitState H) := (Φ.map (Density.pure u)).vonNeumannEntropy
  let score (z : Density H × ℝ) := (Φ.map z.1).vonNeumannEntropy - z.2
  have hf : Continuous f := by unfold f; fun_prop
  have hs : Continuous score := by unfold score; fun_prop
  have hn : (Ensemble.pureCostPairs f).Nonempty := by
    let ρ := Density.maximallyMixed H (Module.finrank_pos (R := ℂ)).ne'
    obtain ⟨s, w, v, hc, _, _⟩ := Φ.exists_pure_ensemble_card_le ρ.spectralEnsemble
    exact ⟨_, s, inferInstance, w, v, by simpa using hc, rfl⟩
  obtain ⟨z, ⟨α, _, w, v, hc, rfl⟩, hmax⟩ :=
    (Ensemble.isCompact_pureCostPairs hf).exists_isMaxOn hn hs.continuousOn
  refine ⟨α, inferInstance, w, v, hc, le_antisymm (Φ.le_holevoChi _) ?_⟩
  rw [Φ.holevoChi_eq_sSup_pure]
  apply csSup_le
  · exact ⟨_, α, inferInstance, w, v, hc, rfl⟩
  rintro _ ⟨β, _, p, u, hp, rfl⟩
  rw [Ensemble.holevoChi, Ensemble.holevoChi, Ensemble.mix_map, Ensemble.mix_map]
  have h := hmax (show ((Ensemble.ofPure p u).mix, ∑ i, p.weights i * f (u i)) ∈
    Ensemble.pureCostPairs f from ⟨β, inferInstance, p, u, hp, rfl⟩)
  exact h

end Qudit.QuantumChannel
