/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Exercise9_22.lean: gateChannelError, le_gateChannelError and
gateChannelError_comp_le become QuantumChannel.angleError, buresAngle_le_angleError
and angleError_comp_le. We specialize the distance to the Bures angle, prove attainment,
and replace unitary invariance by contractivity for arbitrary channels.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.BuresAngle
public import FQFP.CQM.Qudit.Channel.Capacity
import FQFP.CQM.Qudit.State.Ensemble.Compact

/-!
# Worst-case angular error of channels

Nielsen and Chuang, Exercise 9.22. The two channels have a common input and output type.
The next step may change the system. The supremum ranges over input densities only.
For a specified reference, apply the same results to channels tensored with its identity.
-/

@[expose] public noncomputable section

namespace Qudit.QuantumChannel

variable {H K L : Qudit}

/-- Worst-case output angle on a common input, in radians. -/
def angleError (Φ Ψ : QuantumChannel H K) : ℝ :=
  ⨆ ρ, (Φ.map ρ).buresAngle (Ψ.map ρ)

/-- An individual input cannot exceed the uniform error. -/
theorem buresAngle_le_angleError (Φ Ψ : QuantumChannel H K) (ρ : Density H) :
    (Φ.map ρ).buresAngle (Ψ.map ρ) ≤ Φ.angleError Ψ := by
  apply le_ciSup _ ρ
  refine ⟨Real.pi / 2, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact Density.buresAngle_le_pi_div_two ..

/-- On a nonempty input state space some density attains the supremum. -/
theorem isGreatest_angleError [Nonempty (Density H)] (Φ Ψ : QuantumChannel H K) :
    IsGreatest (Set.range fun ρ => (Φ.map ρ).buresAngle (Ψ.map ρ)) (Φ.angleError Ψ) := by
  exact (isCompact_range ((Density.continuous_buresAngle (H := K)).comp
    (Φ.continuous_map.prodMk Ψ.continuous_map))).isGreatest_sSup (Set.range_nonempty _)

/-- The worst-case angle and minimum root fidelity have the same optimizing input. -/
theorem isLeast_fidelity_cos_angleError [Nonempty (Density H)] (Φ Ψ : QuantumChannel H K) :
    IsLeast (Set.range fun ρ => (Φ.map ρ).fidelity (Ψ.map ρ)) (Real.cos (Φ.angleError Ψ)) := by
  obtain ⟨ρ, hρ⟩ := (Φ.isGreatest_angleError Ψ).1
  refine ⟨⟨ρ, by rw [← hρ, Density.cos_buresAngle]⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩
  dsimp only
  rw [← Density.cos_buresAngle]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (Density.buresAngle_nonneg ..)
    (hρ ▸ Real.arccos_le_pi _) (Φ.buresAngle_le_angleError Ψ σ)

/-- Exact conversion to the root-fidelity error used by coding and recovery. -/
theorem approximates_iff_one_sub_cos_angleError_le [Nonempty (Density H)]
    (Φ Ψ : QuantumChannel H K) (ε : ℝ) :
    Φ.Approximates Ψ ε ↔ 1 - Real.cos (Φ.angleError Ψ) ≤ ε := by
  have hm := Φ.isLeast_fidelity_cos_angleError Ψ
  rw [sub_le_comm]
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := hm.1
    exact (h ρ).trans_eq hρ
  · exact fun h ρ => h.trans (hm.2 ⟨ρ, rfl⟩)

/-- One imperfect step adds at most its worst-case angle to the incoming angle. -/
theorem buresAngle_map_map_le (Φ Ψ : QuantumChannel H K) (ρ σ : Density H) :
    (Φ.map ρ).buresAngle (Ψ.map σ) ≤ ρ.buresAngle σ + Φ.angleError Ψ :=
  (Density.buresAngle_triangle _ (Φ.map σ) _).trans
    (add_le_add (Φ.buresAngle_map_le ρ σ) (Φ.buresAngle_le_angleError Ψ σ))

/-- The error of a composite is at most the sum of its two errors, in execution order. -/
theorem angleError_comp_le [Nonempty (Density H)] (Φ Ψ : QuantumChannel H K)
    (Φ' Ψ' : QuantumChannel K L) :
    (Φ'.comp Φ).angleError (Ψ'.comp Ψ) ≤ Φ.angleError Ψ + Φ'.angleError Ψ' := by
  refine ciSup_le fun ρ => ?_
  rw [map_comp, map_comp]
  exact (Φ'.buresAngle_map_map_le Ψ' _ _).trans
    (add_le_add (Φ.buresAngle_le_angleError Ψ ρ) le_rfl)

/-- A known minimum root fidelity determines the worst-case angle. -/
theorem angleError_eq_arccos_of_isLeast (Φ Ψ : QuantumChannel H K) {f : ℝ}
    (hf : IsLeast (Set.range fun ρ => (Φ.map ρ).fidelity (Ψ.map ρ)) f) :
    Φ.angleError Ψ = Real.arccos f := by
  obtain ⟨ρ, hρ⟩ := hf.1
  have : Nonempty (Density H) := ⟨ρ⟩
  apply le_antisymm
  · exact ciSup_le fun σ => Real.arccos_le_arccos (hf.2 ⟨σ, rfl⟩)
  · rw [← hρ]
    exact Φ.buresAngle_le_angleError Ψ ρ

/-- A uniform fidelity guarantee gives a uniform angular bound. -/
theorem Approximates.angleError_le [Nonempty (Density H)] {Φ Ψ : QuantumChannel H K}
    {ε : ℝ} (h : Φ.Approximates Ψ ε) :
    Φ.angleError Ψ ≤ Real.arccos (1 - ε) :=
  ciSup_le fun ρ => Real.arccos_le_arccos (h ρ)

/-- Compose two root-fidelity guarantees by adding angles, capped at a right angle. -/
theorem Approximates.comp {Φ Ψ : QuantumChannel H K} {Φ' Ψ' : QuantumChannel K L}
    {ε δ : ℝ} (h' : Φ'.Approximates Ψ' δ) (h : Φ.Approximates Ψ ε) :
    (Φ'.comp Φ).Approximates (Ψ'.comp Ψ)
      (1 - Real.cos (min (Real.pi / 2) (Real.arccos (1 - ε) + Real.arccos (1 - δ)))) := by
  intro ρ
  have : Nonempty (Density H) := ⟨ρ⟩
  have : Nonempty (Density K) := ⟨Φ.map ρ⟩
  rw [sub_sub_cancel, ← Density.cos_buresAngle]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (Density.buresAngle_nonneg ..)
    ((min_le_left _ _).trans (half_le_self Real.pi_pos.le)) (le_min
      (Density.buresAngle_le_pi_div_two ..) ?_)
  exact ((buresAngle_le_angleError _ _ ρ).trans (angleError_comp_le Φ Ψ Φ' Ψ')).trans
    (add_le_add h.angleError_le h'.angleError_le)

/-- Initial error and every step's angular error add along a changing sequence of systems. -/
theorem buresAngle_trajectory_le {S : ℕ → Qudit}
    (Φ Ψ : ∀ i, QuantumChannel (S i) (S (i + 1))) (ρ σ : Density (S 0)) (n : ℕ) :
    (trajectory Φ ρ n).buresAngle (trajectory Ψ σ n) ≤
      ρ.buresAngle σ + ∑ i ∈ Finset.range n, (Φ i).angleError (Ψ i) := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    rw [trajectory, trajectory, Finset.sum_range_succ, ← add_assoc]
    exact ((Φ n).buresAngle_map_map_le (Ψ n) _ _).trans (add_le_add ih le_rfl)

/-- The angular estimate gives a trace-distance bound for the final outputs.
Capping before taking the sine keeps the estimate valid for large accumulated errors. -/
theorem traceDistance_trajectory_le_sin {S : ℕ → Qudit}
    (Φ Ψ : ∀ i, QuantumChannel (S i) (S (i + 1))) (ρ σ : Density (S 0)) (n : ℕ) :
    (trajectory Φ ρ n).traceDistance (trajectory Ψ σ n) ≤
      Real.sin (min (Real.pi / 2)
        (ρ.buresAngle σ + ∑ i ∈ Finset.range n, (Φ i).angleError (Ψ i))) := by
  apply (Density.traceDistance_le_sin_buresAngle ..).trans
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr (half_pos Real.pi_pos).le).trans (Density.buresAngle_nonneg ..))
    (min_le_left _ _) (le_min (Density.buresAngle_le_pi_div_two ..)
      (buresAngle_trajectory_le Φ Ψ ρ σ n))

end Qudit.QuantumChannel
