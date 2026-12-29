/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Exercise9_17.lean: State.angle, angle_nonneg, angle_le_pi_div_two and
angle_eq_zero_iff become Density.buresAngle and its range and separation lemmas.
AxQM/NC/Ch9/Exercise9_18.lean: State.angle_channel_le becomes
QuantumChannel.buresAngle_map_le for channels between different systems.
The triangle inequality and continuity proofs use FQFP purifications and trace distance.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.FidelityChannel
public import FQFP.CQM.Qudit.Error.FidelityTraceDistance
public import FQFP.CQM.Qudit.State.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Bures angle of density operators

Nielsen and Chuang, Eq. (9.82) and Exercises 9.17–9.18. We use root fidelity.
The trace-distance metric on densities stays in place. The angle is continuous in it.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K : Qudit}

namespace Density

/-- The Bures angle in radians, computed from root fidelity. -/
def buresAngle (ρ σ : Density H) : ℝ := Real.arccos (ρ.fidelity σ)

/-- The angle is nonnegative. -/
theorem buresAngle_nonneg (ρ σ : Density H) : 0 ≤ ρ.buresAngle σ :=
  Real.arccos_nonneg _

/-- The largest possible angle is a right angle. -/
theorem buresAngle_le_pi_div_two (ρ σ : Density H) : ρ.buresAngle σ ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (ρ.fidelity_nonneg σ)

/-- The cosine of the angle recovers root fidelity. -/
theorem cos_buresAngle (ρ σ : Density H) : Real.cos (ρ.buresAngle σ) = ρ.fidelity σ :=
  Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (ρ.fidelity_nonneg σ))
    (ρ.fidelity_le_one σ)

/-- The angle vanishes exactly for equal states. -/
theorem buresAngle_eq_zero_iff (ρ σ : Density H) : ρ.buresAngle σ = 0 ↔ ρ = σ := by
  rw [buresAngle, Real.arccos_eq_zero, ← fidelity_eq_one_iff]
  exact ⟨le_antisymm (ρ.fidelity_le_one σ), fun h => h.ge⟩

/-- Orthogonal supports characterize the maximum angle. -/
theorem buresAngle_eq_pi_div_two_iff (ρ σ : Density H) :
    ρ.buresAngle σ = Real.pi / 2 ↔ ρ.support ⟂ σ.support := by
  rw [buresAngle, Real.arccos_eq_pi_div_two, fidelity_eq_zero_iff]

/-- The angle is symmetric. -/
theorem buresAngle_comm (ρ σ : Density H) : ρ.buresAngle σ = σ.buresAngle ρ :=
  congrArg Real.arccos (ρ.fidelity_comm σ)

/-- Fix the middle purification and align the phases of both outer purifications with it.
The real Hilbert space triangle inequality then bounds the angle between the outer states. -/
theorem buresAngle_triangle (ρ σ τ : Density H) :
    ρ.buresAngle τ ≤ ρ.buresAngle σ + σ.buresAngle τ := by
  obtain ⟨u, hu, hsu⟩ := σ.exists_purification_inner_eq_fidelity ρ σ.purify
    σ.partialTraceRight_pure_purify (LinearMap.finrank_range_le ρ.op)
  obtain ⟨v, hv, hsv⟩ := σ.exists_purification_inner_eq_fidelity τ σ.purify
    σ.partialTraceRight_pure_purify (LinearMap.finrank_range_le τ.op)
  let : InnerProductSpace ℝ (H ⊗ H).state := InnerProductSpace.rclikeToReal ℂ _
  have h := InnerProductGeometry.angle_le_angle_add_angle u.val σ.purify.val v.val
  rw [InnerProductGeometry.angle_comm u.val σ.purify.val] at h
  simp only [InnerProductGeometry.angle, real_inner_eq_re_inner ℂ, UnitState.norm_eq_one,
    one_mul, div_one, hsu, hsv] at h
  rw [buresAngle_comm ρ σ]
  exact (Real.arccos_le_arccos ((Complex.re_le_norm _).trans
    (ρ.norm_inner_le_fidelity τ u v hu hv))).trans h

/-- The sine of the angle bounds trace distance from above. -/
theorem traceDistance_le_sin_buresAngle (ρ σ : Density H) :
    ρ.traceDistance σ ≤ Real.sin (ρ.buresAngle σ) := by
  rw [buresAngle, Real.sin_arccos]
  exact ρ.traceDistance_le_sqrt_one_sub_fidelity_sq σ

/-- Bound the angle in terms of trace distance, including at coincident states. -/
theorem buresAngle_le_arccos_one_sub_traceDistance (ρ σ : Density H) :
    ρ.buresAngle σ ≤ Real.arccos (1 - ρ.traceDistance σ) :=
  Real.arccos_le_arccos (ρ.one_sub_traceDistance_le_fidelity σ)

/-- Changing both endpoints costs at most the sum of their individual angles. -/
theorem abs_buresAngle_sub_le (ρ σ ρ' σ' : Density H) :
    |ρ.buresAngle σ - ρ'.buresAngle σ'| ≤ ρ.buresAngle ρ' + σ.buresAngle σ' := by
  rw [abs_sub_le_iff]
  constructor
  · linarith only [ρ.buresAngle_triangle ρ' σ, ρ'.buresAngle_triangle σ' σ,
      σ.buresAngle_comm σ']
  · linarith only [ρ'.buresAngle_triangle ρ σ', ρ.buresAngle_triangle σ σ',
      ρ.buresAngle_comm ρ']

/-- The Bures angle is jointly continuous for the trace-distance topology. -/
theorem continuous_buresAngle :
    Continuous (fun p : Density H × Density H => p.1.buresAngle p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  let f (q : Density H × Density H) :=
    Real.arccos (1 - dist q.1 p.1) + Real.arccos (1 - dist q.2 p.2)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hp : f p = 0 := by simp [f]
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_)
    (hp ▸ hf.tendsto p : Filter.Tendsto f _ _)
  rw [Real.dist_eq]
  exact (abs_buresAngle_sub_le ..).trans (add_le_add
    (buresAngle_le_arccos_one_sub_traceDistance ..)
    (buresAngle_le_arccos_one_sub_traceDistance ..))

/-- Root fidelity is jointly continuous, even at singular states. -/
theorem continuous_fidelity :
    Continuous (fun p : Density H × Density H => p.1.fidelity p.2) := by
  simpa only [Function.comp_def, cos_buresAngle] using
    Real.continuous_cos.comp (continuous_buresAngle (H := H))

end Density

/-- Quantum channels cannot increase the angle between two input densities. -/
theorem QuantumChannel.buresAngle_map_le (Φ : QuantumChannel H K) (ρ σ : Density H) :
    (Φ.map ρ).buresAngle (Φ.map σ) ≤ ρ.buresAngle σ :=
  Real.arccos_le_arccos (Φ.fidelity_le_map ρ σ)

end Qudit
