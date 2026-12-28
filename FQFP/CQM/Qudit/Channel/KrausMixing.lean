/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
ToMathlib/Analysis/InnerProductSpace/OperatorSum.lean: krausSumₗ_eq_of_mem_unitaryGroup
becomes kraus_eq_of_isometry. The expansion works for distinct input and output
systems and any rectangular mixing matrix with orthonormal columns.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.CompletelyPositive

/-! # Isometric mixing of Kraus operators

Nielsen and Chuang, Theorem 8.2, the direction from a change of Kraus family
to equality of the operations. No normalization or minimality is required.
-/

public section

open scoped Matrix ComplexConjugate

namespace Qudit.Superoperator

/-- An isometry on the branch labels leaves the Kraus sum unchanged. -/
theorem kraus_eq_of_isometry {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {E : ι → H.state →ₗ[ℂ] K.state} {F : κ → H.state →ₗ[ℂ] K.state}
    (U : Matrix κ ι ℂ) (hU : Uᴴ * U = 1) (hF : ∀ i, F i = ∑ j, U i j • E j) :
    kraus F = kraus E := by
  have hc (j k : ι) : ∑ i, conj (U i k) * U i j = if k = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply] using congrArg (fun M => M k j) hU
  ext A x : 2
  simp only [kraus_apply, LinearMap.sum_apply, LinearMap.comp_apply, hF,
    map_sum, map_smulₛₗ, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hc]

end Qudit.Superoperator
