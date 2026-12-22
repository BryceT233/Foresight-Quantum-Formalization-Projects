/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.Channel
public import FQFP.CQM.Qudit.Error.RandomUnitary
public import FQFP.CQM.Qudit.Error.MeasurementComparison

/-! # From channel approximation to experimental error

The diamond norm here has no factor of one half. Both trace distance and total
variation include the factor, so an operator error ε suffices for readout error ε.
-/

public section

namespace Qudit.QuantumChannel

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- On any common input the output trace distance is at most half the diamond norm. -/
theorem traceDistance_le_half_diamondNorm (Φ Ψ : QuantumChannel H K) (ρ : Density H) :
    (Φ.map ρ).traceDistance (Ψ.map ρ) ≤
      (Φ.toSuperoperator - Ψ.toSuperoperator).diamondNorm / 2 := by
  rw [Density.traceDistance, op_map, op_map]
  exact div_le_div_of_nonneg_right
    (Superoperator.traceNorm_apply_density_le_diamondNorm
      (Φ.toSuperoperator - Ψ.toSuperoperator) ρ) zero_le_two

/-- A common finite readout loses no extra factor for the number of outcomes. -/
theorem readout_le_half_diamondNorm (Φ Ψ : QuantumChannel H K) (ρ : Density H) (M : POVM K ι) :
    (∑ i, |M.probability (Φ.map ρ) i - M.probability (Ψ.map ρ) i|) / 2 ≤
      (Φ.toSuperoperator - Ψ.toSuperoperator).diamondNorm / 2 :=
  (M.sum_abs_probability_sub_div_two_le_traceDistance _ _).trans
    (Φ.traceDistance_le_half_diamondNorm Ψ ρ)

/-- An operator certificate controls both the channel and all finite readouts. -/
theorem ofUnitary_error_le (U V : unitary (Operator H)) {ε : ℝ} (h : ‖U.val - V.val‖ ≤ ε) :
    ((ofUnitary U).toSuperoperator - (ofUnitary V).toSuperoperator).diamondNorm ≤ 2 * ε ∧
    ∀ (ρ : Density H) {ι : Type*} [Fintype ι] (M : POVM H ι),
      (∑ i, |M.probability ((ofUnitary U).map ρ) i -
        M.probability ((ofUnitary V).map ρ) i|) / 2 ≤ ε := by
  have hd := (diamondNorm_ofUnitary_sub_le U V).trans (mul_le_mul_of_nonneg_left h zero_le_two)
  exact ⟨hd, fun ρ _ _ M => ((ofUnitary U).readout_le_half_diamondNorm _ ρ M).trans
    ((div_le_iff₀ zero_lt_two).mpr (by rwa [mul_comm ε]))⟩

end Qudit.QuantumChannel
