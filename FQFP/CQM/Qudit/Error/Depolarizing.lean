/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Depolarizing
public import FQFP.CQM.Qudit.Error.EntanglementFidelity
public import FQFP.CQM.Qudit.State.PurityCriterion
import FQFP.CQM.Qudit.State.Composite.Schmidt

/-!
# Fidelity of a depolarizing channel

The input purity determines the exact entanglement fidelity. A purification of
the maximally mixed state attains the worst case over joint inputs. For qubits
this realizes equality in the subspace bound of Nielsen and Chuang, Problem 9.3.
-/

public section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H R : Qudit}

/-- The two marginals of a bipartite pure state have the same purity. -/
theorem Density.purity_partialTraceRight_eq_partialTraceLeft (ψ : UnitState (H ⊗ R)) :
    (Density.pure ψ).partialTraceRight.purity = (Density.pure ψ).partialTraceLeft.purity := by
  simp only [Density.purity_eq_sum_sq,
    Density.sum_eigenvalue_eq_sum_nonzeroEigenvalues _ (· ^ 2) (by norm_num),
    Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft ψ]

namespace QuantumChannel

variable (hd : Module.finrank ℂ H.state ≠ 0) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- The replacement branch contributes the input purity divided by the dimension. -/
theorem entanglementFidelity_depolarizing (ρ : Density H) :
    ρ.entanglementFidelity (depolarizing H hd p hp₀ hp₁) =
      1 - p + p * (ρ.purity / Module.finrank ℂ H.state) := by
  let τ := Density.pure ρ.purify
  have he : ((Density.maximallyMixed H hd).tensor τ.partialTraceLeft).expectation τ.op =
      ρ.purity / Module.finrank ℂ H.state := by
    have hpur : τ.partialTraceLeft.purity = ρ.purity := by
      rw [← Density.purity_partialTraceRight_eq_partialTraceLeft,
        Density.partialTraceRight_pure_purify]
    rw [Density.expectation, Density.expectationComplex, Operator.trace, LinearMap.trace_mul_comm,
      Density.op_tensor, Density.op_maximallyMixed, Operator.tensor_smul_left,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
    change τ.expectation (_ • Operator.tensor 1 τ.partialTraceLeft.op) = _
    rw [Density.expectation_smul, ← Density.expectation_partialTraceLeft, ← hpur, div_eq_inv_mul,
      Density.purity, sq]
    rfl
  change (((depolarizing H hd p hp₀ hp₁).tensor (id H)).map τ).fidelity τ ^ 2 = _
  rw [map_depolarizing_tensor_id, Density.fidelity_pure_sq, Density.expectation_mix,
    he, ← Density.fidelity_pure_sq, Density.fidelity_self, one_pow, mul_one, add_comm]

/-- Every pure input has the same squared fidelity after depolarization. -/
theorem fidelity_sq_depolarizing_pure (u : UnitState H) :
    ((depolarizing H hd p hp₀ hp₁).map (Density.pure u)).fidelity (Density.pure u) ^ 2 =
      1 - p + p / Module.finrank ℂ H.state := by
  rw [← Density.entanglementFidelity_pure, entanglementFidelity_depolarizing,
    (Density.purity_eq_one_iff_isPure _).mpr (Density.isPure_pure u), mul_one_div]

/-- The lower bound holds for every reference dimension and every joint input. -/
theorem le_fidelity_sq_depolarizing_tensor_id (ω : Density (H ⊗ R)) :
    1 - p + p / (Module.finrank ℂ H.state : ℝ) ^ 2 ≤
      (((depolarizing H hd p hp₀ hp₁).tensor (id R)).map ω).fidelity ω ^ 2 := by
  refine le_trans ?_ (ω.entanglementFidelity_le_fidelity_sq _)
  rw [Density.entanglementFidelity_tensor_id, entanglementFidelity_depolarizing]
  have h := trace_pow_depolarizing_le hd 1 zero_le_one le_rfl ω.partialTraceRight 2
  rw [map_depolarizing, Density.mix_one] at h
  change (Density.maximallyMixed H hd).purity ≤ ω.partialTraceRight.purity at h
  rw [Density.purity_maximallyMixed] at h
  apply add_le_add le_rfl
  simpa only [div_eq_mul_inv, sq, mul_inv_rev] using
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h
      (Nat.cast_nonneg (Module.finrank ℂ H.state))) hp₀

/-- A reference of the same dimension suffices to attain the lower bound. -/
theorem isLeast_fidelity_sq_depolarizing_tensor_id :
    IsLeast (Set.range fun ω : Density (H ⊗ H) =>
      (((depolarizing H hd p hp₀ hp₁).tensor (id H)).map ω).fidelity ω ^ 2)
      (1 - p + p / (Module.finrank ℂ H.state : ℝ) ^ 2) := by
  let μ := Density.maximallyMixed H hd
  refine ⟨⟨Density.pure μ.purify, ?_⟩, ?_⟩
  · change μ.entanglementFidelity (depolarizing H hd p hp₀ hp₁) = _
    rw [entanglementFidelity_depolarizing, Density.purity_maximallyMixed]
    simp only [div_eq_mul_inv, sq, mul_inv_rev]
  · rintro _ ⟨ω, rfl⟩
    exact le_fidelity_sq_depolarizing_tensor_id hd p hp₀ hp₁ ω

end QuantumChannel

end Qudit
