/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.PolygonError

/-!
# Acceptance checks for the finite polygon bounds

The full-radius example exercises the inclusive step endpoint at order two.
The half-radius example uses the independent norm hypothesis and the native gate count.
-/

open QuantumProgram TrotterError NormedSpace

attribute [local instance] sweepCellRealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [StarRing A] [CStarRing A] [StarModule ℂ A] [StarModule ℝ A] {m : ℕ}

example (H : Fin m → A) (hH : ∀ i, star (H i) = H i)
    (hJ : commutatorGrowth H ≤ polygonGrowthThreshold m) :
    let r := polygonUniformRadius m / 2
    let X := (-Complex.I) • H
    ‖(((polygonCircuit m 2 r r).denote
      (exponentialGate X (star_neg_I_smul_of_selfAdjoint hH)) : unitary A) : A) -
        exp (List.ofFn X).sum‖ ≤ polygonCircuitConstant m * pairCommutatorNormSum H *
          commutatorGrowth H * r ^ 2 := by
  have hr := half_pos (polygonUniformRadius_pos m)
  have he := (polygonCircuit_error_cost H hH (q := 2) (by decide) (.inr hJ)
    (by simpa using hr) le_rfl).1
  simpa [div_self hr.ne'] using he

example (H : Fin m → A) (hH : ∀ i, star (H i) = H i) {q : ℕ} (hq : 2 ≤ q)
    (hN : generatorNormSum H ≤ (q : ℝ) ^ (2 / 3 : ℝ)) :
    let r := polygonUniformRadius m / q
    (exponentialCount (polygonCircuit m q (r / 2) r) : ℝ) ≤
      (136 * ((2 * m - 1 : ℕ) : ℝ) / polygonUniformRadius m) * (q : ℝ) ^ 2 *
        (Real.log q) ^ 2 :=
  (polygonCircuit_half_error_cost H hH hq (.inl hN)).2

#print axioms norm_polygonMap_sweepRelativeEvolution_le_of_norm
#print axioms norm_polygonMap_sweepRelativeEvolution_le_of_growth
#print axioms norm_polygonMap_sweepRelativeEvolution_le
#print axioms polygonCircuitConstant_pos
#print axioms polygonCircuit_error_cost
#print axioms polygonCircuit_half_error_cost
