/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/PhaseEstimationSuperposition.lean: decouple orthogonal labels in joint
measurements and transfer success bounds.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.POVM
public import FQFP.CQM.Qudit.State.Composite.Basic

/-! # Joint readout of two subsystems and orthogonally tagged superpositions -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComplexConjugate

namespace Qudit.POVM

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Independently measure both factors, keeping both classical labels. -/
def tensor (M : POVM H ι) (N : POVM K κ) : POVM (H ⊗ K) (ι × κ) where
  op ij := Operator.tensor (M.op ij.1) (N.op ij.2)
  positive ij := Operator.isPositive_tensor (M.positive _) (N.positive _)
  sum_op := by
    rw [Fintype.sum_prod_type]
    simp only [← Operator.tensor_sum_right, N.sum_op, ← Operator.tensor_sum_left, M.sum_op]
    exact (Operator.tensorOneHom H K).map_one

/-- A rank-one label effect selects a single summand. The right vectors need only
be an orthonormal family, so a proper orbit subspace is allowed. -/
theorem expectation_tagged (M : POVM H ι) (v : κ → K.state) (hv : Orthonormal ℂ v)
    (a : κ → ℂ) (u : κ → UnitState H) (ψ : UnitState (H ⊗ K))
    (hψ : ψ.val = ∑ j, a j • ((u j).val ⊗ₜ[ℂ] v j)) (i : ι) (k : κ) :
    (Density.pure ψ).expectation (Operator.tensor (M.op i) (Operator.outer (v k) (v k))) =
      ‖a k‖ ^ 2 * M.probability (Density.pure (u k)) i := by
  classical
  rw [Density.expectation_pure, probability_pure, hψ]
  have h : Operator.tensor (M.op i) (Operator.outer (v k) (v k))
      (∑ j, a j • ((u j).val ⊗ₜ[ℂ] v j)) =
      a k • (M.op i (u k).val ⊗ₜ[ℂ] v k) := by
    rw [map_sum, Finset.sum_eq_single k]
    · simp [Operator.outer_apply, hv.1 k]
    · intro j _ hj
      simp [Operator.outer_apply, orthonormal_iff_ite.mp hv, hj.symm]
    · simp
  rw [h, sum_inner, Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp hv, ite_eq_left rfl, mul_one, ← mul_assoc, mul_comm (conj _),
      Complex.mul_conj, ← Complex.sq_norm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp hv, ite_eq_right hj, mul_zero, mul_zero, mul_zero]
  · simp

theorem probability_tensor_ofBasis (M : POVM H ι) (b : OrthonormalBasis κ ℂ K.state)
    (a : κ → ℂ) (u : κ → UnitState H) (ψ : UnitState (H ⊗ K))
    (hψ : ψ.val = ∑ j, a j • ((u j).val ⊗ₜ[ℂ] b j)) (i : ι) (k : κ) :
    (M.tensor (ofBasis b)).probability (Density.pure ψ) (i, k) =
      ‖a k‖ ^ 2 * M.probability (Density.pure (u k)) i :=
  M.expectation_tagged b b.orthonormal a u ψ hψ i k

/-- Transfer a single-input guarantee to the joint event of success and a given label. -/
theorem success_tensor_ofBasis (M : POVM H ι) (b : OrthonormalBasis κ ℂ K.state)
    (a : κ → ℂ) (u : κ → UnitState H) (ψ : UnitState (H ⊗ K))
    (hψ : ψ.val = ∑ j, a j • ((u j).val ⊗ₜ[ℂ] b j)) (k : κ) (G : Finset ι)
    {p : ℝ} (hp : p ≤ ∑ i ∈ G, M.probability (Density.pure (u k)) i) :
    ‖a k‖ ^ 2 * p ≤ ∑ i ∈ G, (M.tensor (ofBasis b)).probability (Density.pure ψ) (i, k) := by
  simp_rw [M.probability_tensor_ofBasis b a u ψ hψ, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

end Qudit.POVM
