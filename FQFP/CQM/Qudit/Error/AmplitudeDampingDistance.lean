/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.AmplitudeDamping
public import FQFP.CQM.Qudit.Channel.FixedPoint
public import FQFP.CQM.Qudit.Error.Bloch
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Sharp trace-distance contraction for amplitude damping

The translation toward the ground state cancels in a difference. The longitudinal
component decays faster than the transverse components for intermediate probabilities.
-/

public section

namespace Qudit.QuantumChannel

variable (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)

/-- The longitudinal difference accounts for the exact gap in the squared contraction bound. -/
theorem traceDistance_amplitudeDamping_sq (ρ σ : Density Qubit) :
    let Φ := amplitudeDamping (ZBasis 2) γ h₀ h₁
    (Φ.map ρ).traceDistance (Φ.map σ) ^ 2 = (1 - γ) * ρ.traceDistance σ ^ 2 -
      γ * (1 - γ) * ((ρ.blochVector.val 2 - σ.blochVector.val 2) / 2) ^ 2 := by
  obtain ⟨r, rfl⟩ := BlochBall.densityEquiv.surjective ρ
  obtain ⟨s, rfl⟩ := BlochBall.densityEquiv.surjective σ
  simp only [BlochBall.densityEquiv, Equiv.coe_fn_mk, map_amplitudeDamping_bloch,
    BlochBall.traceDistance_density, BlochBall.blochVector_density, div_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [BlochBall.amplitudeDamping, ← mul_sub, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h₁)]
  ring

/-- Output trace distance is bounded by the survival amplitude times input distance. -/
theorem traceDistance_amplitudeDamping_le (ρ σ : Density Qubit) :
    let Φ := amplitudeDamping (ZBasis 2) γ h₀ h₁
    (Φ.map ρ).traceDistance (Φ.map σ) ≤ Real.sqrt (1 - γ) * ρ.traceDistance σ := by
  have hs := sub_nonneg.mpr h₁
  apply (sq_le_sq₀ (Density.traceDistance_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (ρ.traceDistance_nonneg σ))).mp
  rw [traceDistance_amplitudeDamping_sq, mul_pow, Real.sq_sqrt hs]
  exact sub_le_self _ (mul_nonneg (mul_nonneg h₀ hs) (sq_nonneg _))

/-- Antipodal equatorial inputs attain the bound, including at both endpoint probabilities. -/
theorem exists_traceDistance_amplitudeDamping_eq :
    let Φ := amplitudeDamping (ZBasis 2) γ h₀ h₁
    ∃ ρ σ : Density Qubit, ρ.traceDistance σ = 1 ∧
      (Φ.map ρ).traceDistance (Φ.map σ) = Real.sqrt (1 - γ) := by
  let r : BlochBall := ⟨!₂[1, 0, 0], by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]⟩
  let s : BlochBall := ⟨-r.val, by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using r.property⟩
  have hd : r.density.traceDistance s.density = 1 := by
    apply (sq_eq_sq₀ (Density.traceDistance_nonneg _ _) zero_le_one).mp
    rw [BlochBall.traceDistance_density, div_pow]
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, s, r]
  refine ⟨r.density, s.density, hd, ?_⟩
  apply (sq_eq_sq₀ (Density.traceDistance_nonneg _ _) (Real.sqrt_nonneg _)).mp
  rw [traceDistance_amplitudeDamping_sq, hd, Real.sq_sqrt (sub_nonneg.mpr h₁),
    BlochBall.blochVector_density, BlochBall.blochVector_density]
  simp [s, r]

include h₁ in
private lemma survivalAmplitude_lt_one (hγ : 0 < γ) : Real.sqrt (1 - γ) < 1 := by
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (sub_nonneg.mpr h₁) (sub_lt_self 1 hγ)

/-- Every positive damping probability strictly decreases distinguishability. -/
theorem strictlyContractive_amplitudeDamping (hγ : 0 < γ) :
    (amplitudeDamping (ZBasis 2) γ h₀ h₁).StrictlyContractive := by
  intro ρ σ hne
  exact (traceDistance_amplitudeDamping_le γ h₀ h₁ ρ σ).trans_lt
    (mul_lt_of_lt_one_left (dist_pos.mpr hne) (survivalAmplitude_lt_one γ h₁ hγ))

/-- With positive damping, every initial state converges to the ground state. -/
theorem tendsto_iterate_amplitudeDamping (hγ : 0 < γ) (ρ : Density Qubit) :
    Filter.Tendsto (fun n => (amplitudeDamping (ZBasis 2) γ h₀ h₁).map^[n] ρ)
      Filter.atTop (nhds (Density.pure (UnitState.ofBasis (ZBasis 2) 0))) := by
  have : Nonempty (Density Qubit) := ⟨ρ⟩
  have hc : ContractingWith ⟨Real.sqrt (1 - γ), Real.sqrt_nonneg _⟩
      (amplitudeDamping (ZBasis 2) γ h₀ h₁).map :=
    ⟨survivalAmplitude_lt_one γ h₁ hγ,
      LipschitzWith.of_dist_le_mul (traceDistance_amplitudeDamping_le γ h₀ h₁)⟩
  rw [hc.fixedPoint_unique (map_amplitudeDamping_ground (ZBasis 2) γ h₀ h₁)]
  exact hc.tendsto_iterate_fixedPoint ρ

end Qudit.QuantumChannel
