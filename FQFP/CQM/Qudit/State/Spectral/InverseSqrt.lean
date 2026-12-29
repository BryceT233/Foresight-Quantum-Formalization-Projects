/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/GeneralizedInverseSqrt.lean: genInvSqrt becomes
Density.invSqrt. We use the density's spectral basis and strengthen
genInvSqrt_mul_self_mul_genInvSqrt_le_one to equality with the support projection.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Spectral.FunctionalCalculus
public import FQFP.CQM.Qudit.State.Spectral.OperatorSqrt
public import FQFP.CQM.Qudit.State.Support

/-!
# Inverse square roots on the support of a density

The reciprocal of a zero eigenvalue is zero. Consequently the products in both
orders with the square root are the orthogonal projection onto the support.
-/

@[expose] public noncomputable section

open scoped ComplexOrder

namespace Qudit.Density

variable {H : Qudit}

/-- A spectral function nonnegative at the eigenvalues gives a positive operator. -/
lemma spectralMap_positive (ρ : Density H) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (ρ.eigenvalue i)) : (ρ.spectralMap f).IsPositive :=
  LinearMap.isPositive_sum _ fun i _ =>
    (Operator.isPositive_outer (ρ.eigenbasis i)).smul_of_nonneg (by exact_mod_cast hf i)

/-- The positive operator square root acts by the scalar square root on eigenvalues. -/
lemma spectralMap_sqrt (ρ : Density H) : ρ.spectralMap Real.sqrt = ρ.op.sqrt := by
  refine (Operator.sqrt_unique ?_ (ρ.spectralMap_positive _ fun _ => Real.sqrt_nonneg _)).symm
  apply ρ.eigenbasis.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, spectralMap_apply_eigenbasis,
    map_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.eigenvalue_nonneg i),
    apply_eigenbasis]

/-- Invert the square root on the support and act by zero on the kernel. -/
def invSqrt (ρ : Density H) : Operator H :=
  ρ.spectralMap (fun x => (Real.sqrt x)⁻¹)

/-- The generalized inverse square root is positive even for singular densities. -/
lemma invSqrt_positive (ρ : Density H) : ρ.invSqrt.IsPositive :=
  ρ.spectralMap_positive _ fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The square root cancels its generalized inverse precisely on the support. -/
theorem sqrt_mul_invSqrt (ρ : Density H) :
    ρ.op.sqrt * ρ.invSqrt = ρ.support.starProjection.toLinearMap := by
  rw [← ρ.spectralMap_sqrt]
  apply ρ.eigenbasis.toBasis.ext
  intro i
  change ρ.spectralMap Real.sqrt (ρ.invSqrt (ρ.eigenbasis i)) =
    ρ.support.starProjection (ρ.eigenbasis i)
  rw [invSqrt, spectralMap_apply_eigenbasis, map_smul, spectralMap_apply_eigenbasis, smul_smul]
  rcases (ρ.eigenvalue_nonneg i).eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_smul, eq_comm,
      Submodule.starProjection_apply_eq_zero_iff, support,
      ρ.positive.isSymmetric.orthogonal_range, LinearMap.mem_ker, ρ.apply_eigenbasis,
      ← hz, Complex.ofReal_zero, zero_smul]
  · rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne',
      Complex.ofReal_one, one_smul, eq_comm, Submodule.starProjection_eq_self_iff]
    refine ⟨(ρ.eigenvalue i : ℂ)⁻¹ • ρ.eigenbasis i, ?_⟩
    rw [map_smul, ρ.apply_eigenbasis, inv_smul_smul₀ (by exact_mod_cast hp.ne')]

/-- Cancellation in the opposite order gives the same projection. -/
theorem invSqrt_mul_sqrt (ρ : Density H) :
    ρ.invSqrt * ρ.op.sqrt = ρ.support.starProjection.toLinearMap := by
  rw [← ρ.sqrt_mul_invSqrt, ← ρ.spectralMap_sqrt]
  exact (ρ.commute_spectralMap ((ρ.commute_spectralMap (Commute.refl _) _).symm) _).eq

/-- Normalizing a singular density produces the identity on its support. -/
theorem invSqrt_mul_op_mul_invSqrt (ρ : Density H) :
    ρ.invSqrt * ρ.op * ρ.invSqrt = ρ.support.starProjection.toLinearMap := by
  rw [← ρ.op.sqrt_mul_sqrt ρ.positive, ← mul_assoc, mul_assoc _ ρ.op.sqrt,
    ρ.invSqrt_mul_sqrt, ρ.sqrt_mul_invSqrt]
  exact LinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr
    (ρ.support.starProjection_apply_mem x)

end Qudit.Density
