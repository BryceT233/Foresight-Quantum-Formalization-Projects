/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/EntanglementFidelityBound.lean
  ContinuousLinearMap.opVariance becomes Density.opVariance. We use a purification
  to identify the best scalar approximation and characterize equality on the support.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Purification.Basic
public import FQFP.CQM.Qudit.State.Support

/-!
# Variance of an arbitrary operator in a quantum state

Kraus operators need not be self-adjoint. Their variance measures the squared
error of replacing their action by a complex scalar on a purification.
-/

@[expose] public noncomputable section

namespace Qudit.Density

variable {H : Qudit} (ρ : Density H) (A : Operator H)

/-- The second moment minus the squared modulus of the complex mean. -/
def opVariance : ℝ :=
  ρ.expectation (star A * A) - ‖ρ.expectationComplex A‖ ^ 2

/-- An operator on the input has the same expectation on the canonical purification. -/
lemma expectationComplex_eq_inner_purify (ρ : Density H) (A : Operator H) :
    ρ.expectationComplex A =
      inner ℂ ρ.purify.val (Operator.tensorOneHom H H A ρ.purify.val) := by
  have h := (pure ρ.purify).expectationComplex_partialTraceRight A
  rw [partialTraceRight_pure_purify, expectationComplex_pure] at h
  exact h

/-- The excess mean squared error of a scalar approximation is the squared
distance from that scalar to the complex mean. -/
theorem expectation_centered_sq (z : ℂ) :
    ρ.expectation (star (A - z • 1) * (A - z • 1)) =
      ρ.opVariance A + ‖ρ.expectationComplex A - z‖ ^ 2 := by
  have hn (B : Operator H) : ‖Operator.tensorOneHom H H B ρ.purify.val‖ ^ 2 =
      ρ.expectation (star B * B) := by
    rw [norm_tensorOneHom_sq, partialTraceRight_pure_purify]
  rw [← hn, map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_smul, ρ.purify.norm_eq_one,
    mul_one, inner_smul_left, ← expectationComplex_eq_inner_purify, hn, opVariance,
    norm_sub_rev (ρ.expectationComplex A), norm_sub_sq (𝕜 := ℂ), RCLike.inner_apply,
    mul_comm (ρ.expectationComplex A)]
  ring

/-- Centering at the mean gives the variance. -/
theorem opVariance_eq_expectation :
    ρ.opVariance A = ρ.expectation (star (A - ρ.expectationComplex A • 1) *
      (A - ρ.expectationComplex A • 1)) := by
  simp only [expectation_centered_sq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

/-- Variance is nonnegative even for nonnormal operators. -/
theorem opVariance_nonneg : 0 ≤ ρ.opVariance A := by
  rw [opVariance_eq_expectation]
  exact ρ.expectation_nonneg (LinearMap.isPositive_adjoint_comp_self _)

/-- Zero variance means scalar action throughout the support, with no restriction
on vectors in the kernel of the density operator. -/
theorem opVariance_eq_zero_iff :
    ρ.opVariance A = 0 ↔ ∃ z : ℂ, ∀ x ∈ ρ.support, A x = z • x := by
  have he (z : ℂ) : ρ.expectation (star (A - z • 1) * (A - z • 1)) = 0 ↔
      ∀ x ∈ ρ.support, A x = z • x := by
    let B := A - z • 1
    change ρ.expectation (B.adjoint ∘ₗ B) = 0 ↔ _
    rw [ρ.expectation_eq_zero_iff (LinearMap.isPositive_adjoint_comp_self B),
      LinearMap.ker_adjoint_comp_self]
    simp only [le_iff_mem_imp_mem, LinearMap.mem_ker, B, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero]
  constructor
  · intro h
    exact ⟨_, (he _).mp ((ρ.opVariance_eq_expectation A).symm.trans h)⟩
  rintro ⟨z, hz⟩
  have h := (he z).mpr hz
  rw [expectation_centered_sq] at h
  exact le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq h) (ρ.opVariance_nonneg A)

/-- Domination of densities transfers variance bounds with the same factor. -/
theorem opVariance_le_mul_of_le_smul {σ : Density H} {c : ℝ} (h : ρ.op ≤ c • σ.op) :
    ρ.opVariance A ≤ c * σ.opVariance A := by
  let B := A - σ.expectationComplex A • 1
  have ht := Complex.re_le_re (B.isPositive_adjoint_comp_self.trace_mul_le_trace_mul_left h)
  rw [mul_smul_comm, ← smul_mul_assoc] at ht
  have he : ρ.expectation (star B * B) ≤ c * σ.expectation (star B * B) :=
    ht.trans_eq (σ.expectation_smul c _)
  rw [← σ.opVariance_eq_expectation, expectation_centered_sq] at he
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans he

end Qudit.Density
