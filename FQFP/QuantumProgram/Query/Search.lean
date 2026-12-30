/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/SearchLowerBoundMultiSolution.lean: markedProj and markedProj_norm_sq
become marked and probability_marked via the orthogonal projection onto a span.
AxQM/Postulates/API/SearchLowerBoundMultiSolution.lean: setOracle becomes phaseOracle.
AxQM/Postulates/API/UniformSuperposition.lean: uniformSuperposition becomes uniform
and uniformSuperposition_inner_quditBasis becomes uniform_amplitude in any basis.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Query.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Marked outcomes and the search oracle (Nielsen and Chuang, §6.1) -/

@[expose] public noncomputable section

open Qudit Finset
open scoped InnerProductSpace

namespace QuantumProgram.Query

variable {H : Qudit} {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H.state)

/-- The subspace spanned by the marked basis vectors. -/
def marked (s : Finset ι) : Submodule ℂ H.state := Submodule.span ℂ (b '' (s : Set ι))

/-- Flip the phase on the target subspace and fix its orthogonal complement. -/
def phaseOracle (S : Submodule ℂ H.state) : H.state ≃ₗᵢ[ℂ] H.state := Sᗮ.reflection

/-- The oracle differs from the identity by minus twice the marked projection. -/
theorem phaseOracle_apply (S : Submodule ℂ H.state) (v : H.state) :
    phaseOracle S v = v - (2 : ℂ) • S.starProjection v := by
  rw [phaseOracle, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    neg_sub, two_smul ℕ, two_smul ℂ]

/-- The marked projector acts diagonally in the search basis. -/
theorem project_basis [DecidableEq ι] (s : Finset ι) (i : ι) :
    (marked b s).starProjection (b i) = if i ∈ s then b i else 0 := by
  split
  next hi =>
    rw [Submodule.starProjection_eq_self_iff]
    exact Submodule.subset_span (Set.mem_image_of_mem b hi)
  next hi =>
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    have h : marked b s ≤ (ℂ ∙ b i)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [b.inner_eq_ite]
      have hji : j ≠ i := by rintro rfl; exact hi hj
      exact ite_eq_right hji
    exact fun _ hx => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h hx)

/-- Exactly the marked basis vectors acquire a minus sign. -/
theorem phaseOracle_basis [DecidableEq ι] (s : Finset ι) (i : ι) :
    phaseOracle (marked b s) (b i) = if i ∈ s then -b i else b i := by
  rw [phaseOracle_apply, project_basis]
  split <;> simp [two_smul]

/-- The sum of the marked Born probabilities equals the squared projected norm. -/
theorem probability_marked (s : Finset ι) (ψ : UnitState H) :
    ∑ i ∈ s, (POVM.ofBasis b).probability (Density.pure ψ) i =
      ‖(marked b s).starProjection ψ.val‖ ^ 2 := by
  classical
  rw [← b.sum_sq_norm_inner_right]
  conv_lhs => rw [← univ_inter s, ← sum_ite_mem]
  simp only [POVM.probability_ofBasis_pure, ← Submodule.inner_starProjection_left_eq_right,
    project_basis]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi]

variable [Nonempty ι]

/-- Equal positive amplitudes on the entire search register. -/
def uniform : UnitState H :=
  let v : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun _ => ((Real.sqrt (Fintype.card ι) : ℂ))⁻¹
  ⟨b.repr.symm v, by
    rw [state.normalized_iff_norm_eq_one, LinearIsometryEquiv.norm_map,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, inv_pow,
      Real.sq_sqrt, Fintype.card_ne_zero]⟩

/-- Uniform preparation fixes the global phase by taking positive coefficients. -/
theorem uniform_amplitude (i : ι) :
    inner ℂ (b i) (uniform b).val = (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ := by
  simp [← b.repr_apply_apply, uniform]

/-- The initial success probability is the fraction of marked labels. -/
theorem uniform_weight (s : Finset ι) :
    ‖(marked b s).starProjection (uniform b).val‖ ^ 2 =
      (s.card : ℝ) / Fintype.card ι := by
  rw [← probability_marked]
  simp [POVM.probability_ofBasis_pure, uniform_amplitude,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, inv_pow, Real.sq_sqrt, div_eq_mul_inv]

end QuantumProgram.Query
