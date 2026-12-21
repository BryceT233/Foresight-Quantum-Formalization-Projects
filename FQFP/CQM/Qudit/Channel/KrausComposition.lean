/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.Choi

/-!
# Kraus families of composite and pure processes

A Kraus sum realizing one conjugation has no independent branches. The Choi
operator is an outer square, so each vectorized branch lies on the same line.
-/

public section

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace Qudit

variable {H K L : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every summand of a rank-one outer square is supported on the same line. -/
theorem Operator.mem_span_of_sum_outer_eq_outer {w : H.state} {v : ι → H.state}
    (h : ∑ i, outer (v i) (v i) = outer w w) (i : ι) :
    v i ∈ Submodule.span ℂ {w} := by
  rw [← (Submodule.span ℂ {w}).orthogonal_orthogonal]
  rw [Submodule.mem_orthogonal']
  intro z hz
  have he := congrArg (fun A : Operator H => (inner ℂ z (A z)).re) h
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
  simp only [LinearMap.sum_apply, inner_sum, inner_outer_self, Complex.re_sum,
    Complex.ofReal_re, hw, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖inner ℂ (v j) z‖).mp
    he i (Finset.mem_univ _)
  simpa using hi

namespace Superoperator

/-- Precomposing a Kraus map with a pure process precomposes every branch. -/
theorem kraus_comp_conjugate (f : H.state →ₗ[ℂ] K.state) (g : ι → K.state →ₗ[ℂ] L.state) :
    kraus g ∘ₗ conjugate f = kraus (fun i => g i ∘ₗ f) := by
  apply LinearMap.ext
  intro A
  simp only [kraus, conjugate_comp, LinearMap.comp_apply, LinearMap.sum_apply]

/-- The Kraus family of a composite is indexed by the two successive branch labels. -/
theorem kraus_comp_kraus (f : ι → H.state →ₗ[ℂ] K.state) (g : κ → K.state →ₗ[ℂ] L.state) :
    kraus g ∘ₗ kraus f = kraus (fun p : κ × ι => g p.1 ∘ₗ f p.2) := by
  apply LinearMap.ext
  intro A
  simp only [kraus, Fintype.sum_prod_type, conjugate_comp, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_comm

/-- Scaling a branch by an amplitude scales its action by the squared modulus. -/
theorem conjugate_smul (c : ℂ) (f : H.state →ₗ[ℂ] K.state) :
    conjugate (c • f) = (c * conj c) • conjugate f := by
  apply LinearMap.ext
  intro A
  simp only [conjugate_apply, map_smulₛₗ, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.smul_apply, smul_smul]
  rw [mul_comm]

/-- Vectorizing a map in any input basis loses no information. -/
theorem vectorize_injective (b : OrthonormalBasis ι ℂ H.state) :
    Function.Injective (vectorize (K := K) b) := by
  intro f g h
  apply b.toBasis.ext
  intro i
  apply ext_inner_left ℂ
  intro y
  rw [OrthonormalBasis.coe_toBasis, ← inner_vectorize b f y i, ← inner_vectorize b g y i, h]

/-- Every branch of a pure process is a scalar multiple of its defining map.
This also covers the zero map and nonminimal representations. -/
theorem exists_smul_of_kraus_eq_conjugate {f : ι → H.state →ₗ[ℂ] K.state}
    {g : H.state →ₗ[ℂ] K.state} (h : kraus f = conjugate g) (i : ι) :
    ∃ c : ℂ, f i = c • g := by
  let b := stdOrthonormalBasis ℂ H.state
  have hc := congrArg (choi b) h
  simp only [kraus, map_sum, choi_conjugate] at hc
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp
    (Operator.mem_span_of_sum_outer_eq_outer (v := fun j => vectorize b (f j)) hc i)
  exact ⟨c, vectorize_injective b (by rw [map_smul]; exact he.symm)⟩

/-- A common branch direction gives a uniform nonnegative factor on every input. -/
theorem exists_nonneg_smul_of_forall_smul {f : ι → H.state →ₗ[ℂ] K.state}
    {g : H.state →ₗ[ℂ] K.state} (h : ∀ i, ∃ c : ℂ, f i = c • g) :
    ∃ p : ℝ, 0 ≤ p ∧ kraus f = (p : ℂ) • conjugate g := by
  choose c hc using h
  refine ⟨∑ i, ‖c i‖ ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  simp only [kraus, hc, conjugate_smul, Complex.mul_conj', ← Finset.sum_smul,
    Complex.ofReal_sum, Complex.ofReal_pow]

end Superoperator

end Qudit
