/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/StatePrep/VariationalOptimization/GapCertificate.lean
groundPopulation and gapCertificate motivate population_leakage and population_lower.
Here spectral outcomes group all ground vectors and the input density can be mixed.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.Measurement.Observable
public import FQFP.CQM.Qudit.Error.FidelityTraceDistance

/-! # Ground-space certification from an energy upper bound -/

@[expose] public noncomputable section

namespace Qudit.Observable

variable {H : Qudit} {A : Observable H} {a : A.spectralValues} {Δ u : ℝ}

/-- The energy a is isolated from all higher spectral outcomes by at least Δ.
The corresponding spectral projector may have arbitrary rank. -/
structure GroundGap (A : Observable H) (a : A.spectralValues) (Δ : ℝ) : Prop where
  positive : 0 < Δ
  separation : ∀ b : A.spectralValues, b ≠ a → a.val + Δ ≤ b.val

namespace GroundGap

variable (h : A.GroundGap a Δ) (ρ : Density H)

include h in
theorem population_leakage :
    Δ * (1 - A.spectralMeasurement.probability ρ a) ≤ A.expectation ρ - a.val := by
  classical
  let p := A.spectralMeasurement.probability ρ
  have hp : ∑ b, p b = 1 := POVM.sum_probability ..
  have step (b : A.spectralValues) :
      Δ * (p b - if b = a then p b else 0) ≤ b.val * p b - a.val * p b := by
    by_cases hb : b = a
    · simp [hb]
    rw [ite_eq_right hb, sub_zero, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr (h.separation b hb))
      (POVM.probability_nonneg ..)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun b _ => step b
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), hp, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hp, mul_one] at hs
  rw [A.expectation_eq_sum]
  exact hs

include h in
theorem population_lower (hu : A.expectation ρ ≤ u) :
    1 - (u - a.val) / Δ ≤ A.spectralMeasurement.probability ρ a := by
  rw [sub_le_comm, le_div_iff₀ h.positive, mul_comm]
  exact (h.population_leakage ρ).trans (sub_le_sub hu le_rfl)

include h in
/-- For a rank-one ground projector, population is squared root fidelity.
The trace-distance bound uses the same energy budget. -/
theorem pure_bounds (v : UnitState H) (hv : A.spectralMeasurement.op a = (Density.pure v).op)
    (hu : A.expectation ρ ≤ u) :
    Real.sqrt (1 - (u - a.val) / Δ) ≤ ρ.fidelity (Density.pure v) ∧
    ρ.traceDistance (Density.pure v) ≤ Real.sqrt ((u - a.val) / Δ) := by
  have hp := h.population_lower ρ hu
  rw [POVM.probability, hv, ← Density.fidelity_pure_sq] at hp
  constructor
  · exact (Real.sqrt_le_sqrt hp).trans_eq (Real.sqrt_sq (Density.fidelity_nonneg ..))
  · apply Real.le_sqrt_of_sq_le
    linarith only [hp, ρ.traceDistance_sq_add_fidelity_sq_le_one (Density.pure v)]

end GroundGap

end Qudit.Observable
