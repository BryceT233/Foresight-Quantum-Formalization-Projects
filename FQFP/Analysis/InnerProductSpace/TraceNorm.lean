/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.InnerProductSpace.PositiveTrace

/-!
# The finite-dimensional trace norm

The trace norm is the dual of the Hilbert-space operator norm under the trace pairing
(Watrous, *The Theory of Quantum Information*, equation (1.173), with `p = 1`).
This avoids imposing a second norm instance on linear endomorphisms. All operator
norms below are those of continuous linear maps on the given inner product space.

## Main definitions and results

* `LinearMap.traceNorm` defines the trace norm as the dual norm of the trace pairing.
* `LinearMap.opNorm_le_traceNorm` bounds the operator norm by the trace norm.
* `LinearMap.traceNorm_rankOne` computes the trace norm of a rank-one map.
* `LinearMap.traceNorm_comp_le` bounds two-sided composition across different dimensions.
* `LinearMap.sum_abs_re_inner_le_traceNorm` bounds the sum of absolute real diagonal entries in an
  orthonormal basis by the trace norm.
* `LinearMap.IsSymmetric.traceNorm_eq_sum_abs_eigenvalues` computes the trace norm of a self-adjoint
  operator from its eigenvalues.
* `LinearMap.IsSymmetric.traceNorm_map_le` bounds the trace norm after a positive trace-preserving
  map acts on a self-adjoint operator.
-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace LinearMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Trace pairing with an operator, as a continuous functional on the operator-norm space. -/
def traceFunctional (A : E →ₗ[ℂ] E) : (E →L[ℂ] E) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => trace ℂ E (B.toLinearMap * A)
      map_add' := fun B C => by simp [add_mul]
      map_smul' := fun c B => by simp }

/-- The trace norm, in its operator-norm dual characterization. -/
def traceNorm (A : E →ₗ[ℂ] E) : ℝ := ‖traceFunctional A‖

/-- Evaluation of the trace functional. -/
lemma traceFunctional_apply (A : E →ₗ[ℂ] E) (B : E →L[ℂ] E) :
    traceFunctional A B = trace ℂ E (B.toLinearMap * A) := rfl

/-- The trace functional is additive in its parameter. -/
lemma traceFunctional_add (A B : E →ₗ[ℂ] E) :
    traceFunctional (A + B) = traceFunctional A + traceFunctional B := by
  ext C
  simp [traceFunctional_apply, mul_add]

/-- The trace functional is homogeneous in its parameter. -/
lemma traceFunctional_smul (c : ℂ) (A : E →ₗ[ℂ] E) :
    traceFunctional (c • A) = c • traceFunctional A := by
  ext B
  simp [traceFunctional_apply]

/-- The trace pairing as a linear map in its operator argument. -/
def traceFunctionalLinear : (E →ₗ[ℂ] E) →ₗ[ℂ] ((E →L[ℂ] E) →L[ℂ] ℂ) where
  toFun := traceFunctional
  map_add' := traceFunctional_add
  map_smul' := traceFunctional_smul

/-- Trace norms are nonnegative. -/
lemma traceNorm_nonneg (A : E →ₗ[ℂ] E) : 0 ≤ traceNorm A :=
  norm_nonneg (traceFunctional A)

/-- The zero operator has trace norm zero. -/
lemma traceNorm_zero : traceNorm (0 : E →ₗ[ℂ] E) = 0 := by
  change ‖traceFunctionalLinear (0 : E →ₗ[ℂ] E)‖ = 0
  rw [map_zero, ContinuousLinearMap.opNorm_zero]

/-- The triangle inequality for the trace norm. -/
lemma traceNorm_add_le (A B : E →ₗ[ℂ] E) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  simpa only [traceNorm, traceFunctional_add] using norm_add_le (traceFunctional A)
    (traceFunctional B)

/-- The trace norm of a difference is at most the sum of the trace norms. -/
lemma traceNorm_sub_le (A B : E →ₗ[ℂ] E) :
    traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  change ‖traceFunctionalLinear (A - B)‖ ≤ _
  rw [map_sub]
  exact norm_sub_le (traceFunctional A) (traceFunctional B)

/-- The triangle inequality through an intermediate operator. -/
lemma traceNorm_sub_triangle (A B C : E →ₗ[ℂ] E) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using traceNorm_add_le (A - B) (B - C)

/-- The trace norm of a finite sum is at most the sum of the trace norms. -/
lemma traceNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → E →ₗ[ℂ] E) :
    traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  change ‖traceFunctionalLinear (∑ i ∈ s, A i)‖ ≤ _
  rw [map_sum]
  exact norm_sum_le s (fun i => traceFunctional (A i))

/-- Absolute homogeneity of the trace norm. -/
lemma traceNorm_smul (c : ℂ) (A : E →ₗ[ℂ] E) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  let : NormedAddCommGroup ((E →L[ℂ] E) →L[ℂ] ℂ) := inferInstance
  let : NormedSpace ℂ ((E →L[ℂ] E) →L[ℂ] ℂ) := inferInstance
  rw [traceNorm, traceFunctional_smul]
  exact norm_smul c (traceFunctional A)

/-- Negation preserves the trace norm. -/
lemma traceNorm_neg (A : E →ₗ[ℂ] E) : traceNorm (-A) = traceNorm A := by
  simpa using traceNorm_smul (-1) A

/-- A convex combination of operators in a trace-norm ball stays in the ball. -/
lemma traceNorm_weighted_sum_le {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (X : ι → (E →ₗ[ℂ] E)) {b : ℝ}
    (hX : ∀ i, LinearMap.traceNorm (X i) ≤ b) :
    LinearMap.traceNorm (∑ i, (p i : ℂ) • X i) ≤ b := by
  apply (LinearMap.traceNorm_sum_le _ _).trans
  simp only [LinearMap.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)]
  calc
    _ ≤ ∑ i, p i * b :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX i) (hp i)
    _ = b := by rw [← Finset.sum_mul, hs, one_mul]

/-- The trace pairing is bounded by the operator norm times the trace norm. -/
lemma norm_trace_mul_le (A B : E →ₗ[ℂ] E) :
    ‖trace ℂ E (B * A)‖ ≤ ‖B.toContinuousLinearMap‖ * traceNorm A := by
  simpa only [traceNorm, traceFunctional_apply, coe_toContinuousLinearMap, mul_comm] using
    (traceFunctional A).le_opNorm B.toContinuousLinearMap

/-- A pointwise bound on trace pairings bounds the trace norm. -/
lemma traceNorm_le {A : E →ₗ[ℂ] E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ B : E →L[ℂ] E, ‖trace ℂ E (B.toLinearMap * A)‖ ≤ r * ‖B‖) :
    traceNorm A ≤ r := (traceFunctional A).opNorm_le_bound hr h

/-- The modulus of the trace is at most the trace norm, including on the zero space. -/
lemma norm_trace_le_traceNorm (A : E →ₗ[ℂ] E) : ‖trace ℂ E A‖ ≤ traceNorm A := by
  have h := (traceFunctional A).le_opNorm (ContinuousLinearMap.id ℂ E)
  simp only [traceFunctional_apply, ContinuousLinearMap.coe_id] at h
  exact h.trans (mul_le_of_le_one_right (traceNorm_nonneg A) ContinuousLinearMap.norm_id_le)

open InnerProductSpace in
/-- Pairing with a rank-one map extracts a matrix coefficient. -/
lemma trace_mul_rankOne (A : E →ₗ[ℂ] E) (x y : E) :
    trace ℂ E (A * (rankOne ℂ x y).toLinearMap) = inner ℂ y (A x) := by
  change trace ℂ E (A.toContinuousLinearMap.comp (rankOne ℂ x y)).toLinearMap = _
  rw [comp_rankOne, trace_rankOne]
  rfl

/-- The operator norm is bounded by the trace norm. -/
lemma opNorm_le_traceNorm (A : E →ₗ[ℂ] E) : ‖A.toContinuousLinearMap‖ ≤ traceNorm A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (traceNorm_nonneg A)
  intro x
  change ‖A x‖ ≤ _
  by_cases hx : A x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (traceNorm_nonneg A) (norm_nonneg _)
  have h := (traceFunctional A).le_opNorm (InnerProductSpace.rankOne ℂ x (A x))
  rw [traceFunctional_apply, trace_mul_comm, trace_mul_rankOne, inner_self_eq_norm_sq_to_K,
    norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), InnerProductSpace.norm_rankOne,
    pow_two, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp h

/-- A rank-one map has trace norm equal to the product of the two vector norms. -/
lemma traceNorm_rankOne (x y : E) :
    traceNorm (InnerProductSpace.rankOne ℂ x y).toLinearMap = ‖x‖ * ‖y‖ := by
  apply le_antisymm
  · apply traceNorm_le (by positivity)
    intro B
    rw [trace_mul_rankOne]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (B.le_opNorm x) (norm_nonneg y)).trans_eq (by ac_rfl))
  · rw [← InnerProductSpace.norm_rankOne (𝕜 := ℂ)]
    exact opNorm_le_traceNorm _

/-- Composing on either side costs at most the product of the two operator norm bounds.
The input and output endomorphisms may act on spaces of different dimensions. -/
lemma traceNorm_comp_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (X : E →ₗ[ℂ] E) (f : E →ₗ[ℂ] F) (g : F →ₗ[ℂ] E) {a b : ℝ}
    (hf : ‖f.toContinuousLinearMap‖ ≤ a) (hg : ‖g.toContinuousLinearMap‖ ≤ b) :
    traceNorm (f ∘ₗ X ∘ₗ g) ≤ a * b * traceNorm X := by
  have ha := (norm_nonneg _).trans hf
  have hb := (norm_nonneg _).trans hg
  have hX := traceNorm_nonneg X
  apply traceNorm_le (by positivity)
  intro B
  change ‖trace ℂ F (((B.toLinearMap ∘ₗ f) ∘ₗ X) ∘ₗ g)‖ ≤ _
  rw [trace_comp_comm']
  have h : ‖g.toContinuousLinearMap.comp (B.comp f.toContinuousLinearMap)‖ ≤ b * (‖B‖ * a) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hg
      ((B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _)))
      (norm_nonneg _) hb)
  exact (norm_trace_mul_le X (g ∘ₗ B.toLinearMap ∘ₗ f)).trans
    ((mul_le_mul_of_nonneg_right h hX).trans_eq (by ac_rfl))

/-- Multiplication on the left costs at most the Hilbert-space operator norm. -/
lemma traceNorm_mul_le_opNorm (A B : E →ₗ[ℂ] E) :
    traceNorm (A * B) ≤ ‖A.toContinuousLinearMap‖ * traceNorm B := by
  simpa only [comp_id, mul_one, Module.End.mul_eq_comp] using
    traceNorm_comp_le B A LinearMap.id le_rfl ContinuousLinearMap.norm_id_le

/-- Multiplication on the right costs at most the Hilbert-space operator norm. -/
lemma traceNorm_mul_le_traceNorm (A B : E →ₗ[ℂ] E) :
    traceNorm (A * B) ≤ traceNorm A * ‖B.toContinuousLinearMap‖ := by
  simpa only [id_comp, one_mul, Module.End.mul_eq_comp, mul_comm] using
    traceNorm_comp_le A LinearMap.id B ContinuousLinearMap.norm_id_le le_rfl

/-- The trace norm of a commutator is controlled by one operator norm and one trace norm. -/
lemma traceNorm_commutator_le (A X : E →ₗ[ℂ] E) :
    traceNorm (A * X - X * A) ≤ 2 * ‖A.toContinuousLinearMap‖ * traceNorm X := by
  refine (traceNorm_sub_le _ _).trans ?_
  exact (add_le_add (traceNorm_mul_le_opNorm A X) (traceNorm_mul_le_traceNorm X A)).trans_eq
    (by ring)

/-- Taking adjoints preserves the Hilbert-space operator norm. -/
lemma opNorm_adjoint (A : E →ₗ[ℂ] E) :
    ‖A.adjoint.toContinuousLinearMap‖ = ‖A.toContinuousLinearMap‖ := by
  have := FiniteDimensional.completeSpace ℂ E
  rw [adjoint_toContinuousLinearMap]
  exact norm_star A.toContinuousLinearMap

/-- Two-sided multiplication with an adjoint costs the product of the operator bounds. -/
lemma traceNorm_mul_mul_adjoint_le (A X B : E →ₗ[ℂ] E) {a b : ℝ}
    (ha : ‖A.toContinuousLinearMap‖ ≤ a) (hb : ‖B.toContinuousLinearMap‖ ≤ b) :
    traceNorm (A * X * B.adjoint) ≤ a * b * traceNorm X :=
  traceNorm_comp_le X A B.adjoint ha ((opNorm_adjoint B).trans_le hb)

/-- Conjugation by nearby contractions has trace-norm error at most twice their distance. -/
lemma traceNorm_conjugate_sub_le (A U V : E →ₗ[ℂ] E)
    (hU : ‖U.toContinuousLinearMap‖ ≤ 1) (hV : ‖V.toContinuousLinearMap‖ ≤ 1) :
    traceNorm (U * A * U.adjoint - V * A * V.adjoint) ≤
      2 * ‖(U - V).toContinuousLinearMap‖ * traceNorm A := by
  have hsplit : U * A * U.adjoint - V * A * V.adjoint =
      (U - V) * A * U.adjoint + V * A * (U - V).adjoint := by
    rw [map_sub]
    noncomm_ring
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans ((add_le_add
    (traceNorm_mul_mul_adjoint_le (U - V) A U le_rfl hU)
    (traceNorm_mul_mul_adjoint_le V A (U - V) hV le_rfl)).trans_eq ?_)
  rw [one_mul, mul_one, ← two_mul, mul_assoc]

/-- A trace norm vanishes only at the zero operator. -/
lemma traceNorm_eq_zero_iff (A : E →ₗ[ℂ] E) : traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hA := norm_le_zero_iff.mp ((opNorm_le_traceNorm A).trans_eq h)
    exact congrArg ContinuousLinearMap.toLinearMap hA
  · rintro rfl
    exact traceNorm_zero

/-- The trace norm of a self-adjoint operator is bounded by the sum of absolute eigenvalues. -/
lemma IsSymmetric.traceNorm_le_sum_abs_eigenvalues {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) :
    traceNorm A ≤ ∑ i, |hA.eigenvalues rfl i| := by
  classical
  apply traceNorm_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro B
  rw [trace_eq_sum_inner _ (hA.eigenvectorBasis rfl), Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [mul_apply_eq_comp, hA.apply_eigenvectorBasis, map_smul, inner_smul_right,
    norm_mul, RCLike.norm_ofReal]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ‖inner ℂ (hA.eigenvectorBasis rfl i) (B (hA.eigenvectorBasis rfl i))‖ ≤
        ‖hA.eigenvectorBasis rfl i‖ * ‖B (hA.eigenvectorBasis rfl i)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖hA.eigenvectorBasis rfl i‖ * (‖B‖ * ‖hA.eigenvectorBasis rfl i‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ := by simp

/-- A uniform bound on diagonal entries in an orthonormal basis bounds the operator norm. -/
lemma opNorm_le_of_diagonal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (A : E →ₗ[ℂ] E) (c : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, A (b i) = c i • b i) (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖A.toContinuousLinearMap‖ ≤ C := by
  classical
  have hcoord (x : E) (i : ι) : inner ℂ (b i) (A x) = c i * inner ℂ (b i) x := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hA, inner_sum, inner_smul_right, b.inner_eq_ite]
    simp [mul_ite, ← b.repr_apply_apply, mul_comm]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  simp only [coe_toContinuousLinearMap']
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← b.sum_sq_norm_inner_right (A x), mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hcoord, norm_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)) 2

/-- An operator diagonal in an orthonormal basis with contractive entries is a contraction. -/
lemma opNorm_le_one_of_diagonal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (A : E →ₗ[ℂ] E) (c : ι → ℂ)
    (hA : ∀ i, A (b i) = c i • b i) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖A.toContinuousLinearMap‖ ≤ 1 :=
  opNorm_le_of_diagonal b A c zero_le_one hA hc

/-- The sum of absolute real diagonal entries in any orthonormal basis is bounded
by the trace norm, without any self-adjointness assumption. -/
lemma sum_abs_re_inner_le_traceNorm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (A : E →ₗ[ℂ] E) :
    ∑ i, |(inner ℂ (b i) (A (b i))).re| ≤ traceNorm A := by
  classical
  let c : ι → ℂ := fun i ↦ if 0 ≤ (inner ℂ (b i) (A (b i))).re then 1 else -1
  let S := b.toBasis.constr ℂ (fun i ↦ c i • b i)
  have hS (i) : S (b i) = c i • b i := b.toBasis.constr_basis ℂ _ i
  have hn : ‖S.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_one_of_diagonal b S c hS (fun i ↦ by
      dsimp [c]
      split <;> simp)
  have ht : (trace ℂ E (A * S)).re = ∑ i, |(inner ℂ (b i) (A (b i))).re| := by
    rw [trace_eq_sum_inner _ b, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_apply_eq_comp, hS, map_smul, inner_smul_right]
    dsimp only [c]
    split_ifs with hi
    · simp [abs_of_nonneg hi]
    · simp [abs_of_neg (lt_of_not_ge hi)]
  rw [← ht, trace_mul_comm ℂ A S]
  exact (Complex.re_le_norm _).trans
    ((norm_trace_mul_le A S).trans (mul_le_of_le_one_left (traceNorm_nonneg A) hn))

/-- On self-adjoint operators the dual trace norm is the sum of absolute eigenvalues. -/
lemma IsSymmetric.traceNorm_eq_sum_abs_eigenvalues {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) :
    traceNorm A = ∑ i, |hA.eigenvalues rfl i| := by
  apply le_antisymm hA.traceNorm_le_sum_abs_eigenvalues
  simpa only [hA.apply_eigenvectorBasis, inner_smul_right, OrthonormalBasis.inner_eq_one,
    mul_one, Complex.coe_algebraMap, Complex.ofReal_re] using
    sum_abs_re_inner_le_traceNorm (hA.eigenvectorBasis rfl) A

/-- On positive operators the trace norm is the real trace. -/
lemma IsPositive.traceNorm_eq_re_trace {A : E →ₗ[ℂ] E} (hA : A.IsPositive) :
    traceNorm A = (trace ℂ E A).re := by
  rw [hA.isSymmetric.traceNorm_eq_sum_abs_eigenvalues]
  change _ = RCLike.re (trace ℂ E A)
  rw [hA.isSymmetric.re_trace_eq_sum_eigenvalues rfl]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hA.nonneg_eigenvalues rfl i)

/-- A positive operator has zero real trace exactly when the operator is zero. -/
lemma IsPositive.re_trace_eq_zero_iff {A : E →ₗ[ℂ] E} (hA : A.IsPositive) :
    (trace ℂ E A).re = 0 ↔ A = 0 := by
  rw [← hA.traceNorm_eq_re_trace, traceNorm_eq_zero_iff]

/-- Spectral decomposition of a self-adjoint operator into rank-one orthogonal projections. -/
lemma IsSymmetric.eq_sum_smul_rankOne {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) :
    A = ∑ i, (hA.eigenvalues rfl i : ℂ) •
      (InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis rfl i)
        (hA.eigenvectorBasis rfl i)).toLinearMap := by
  classical
  let b := hA.eigenvectorBasis rfl
  apply b.toBasis.ext
  intro j
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]
  simp [b, (hA.eigenvectorBasis rfl).inner_eq_ite, smul_ite]

/-- Positive trace-preserving linear maps contract the trace norm of self-adjoint inputs.
Complete positivity is not needed for this unextended inequality. -/
lemma IsSymmetric.traceNorm_map_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric)
    (Φ : (E →ₗ[ℂ] E) →ₗ[ℂ] (F →ₗ[ℂ] F))
    (hpos : ∀ B, B.IsPositive → (Φ B).IsPositive)
    (htr : ∀ B, trace ℂ F (Φ B) = trace ℂ E B) :
    traceNorm (Φ A) ≤ traceNorm A := by
  classical
  let b := hA.eigenvectorBasis rfl
  have hn (i) : traceNorm (Φ (InnerProductSpace.rankOne ℂ (b i) (b i)).toLinearMap) = 1 := by
    rw [(hpos _
      (InnerProductSpace.isPositive_rankOne_self (b i)).toLinearMap).traceNorm_eq_re_trace,
      htr, InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    norm_num
  calc
    traceNorm (Φ A) = traceNorm (∑ i, (hA.eigenvalues rfl i : ℂ) •
        Φ (InnerProductSpace.rankOne ℂ (b i) (b i)).toLinearMap) := by
      conv_lhs => rw [hA.eq_sum_smul_rankOne]
      rw [map_sum]
      simp only [map_smul, b]
    _ ≤ ∑ i, traceNorm ((hA.eigenvalues rfl i : ℂ) •
        Φ (InnerProductSpace.rankOne ℂ (b i) (b i)).toLinearMap) := traceNorm_sum_le _ _
    _ = traceNorm A := by
      simp only [traceNorm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
        hA.traceNorm_eq_sum_abs_eigenvalues]

/-- Centering an operator effect produces a contraction. -/
lemma opNorm_add_self_sub_one_le {A : E →ₗ[ℂ] E} (h₀ : A.IsPositive) (h₁ : A ≤ 1) :
    ‖(A + A - 1).toContinuousLinearMap‖ ≤ 1 := by
  let b := h₀.isSymmetric.eigenvectorBasis rfl
  let c (i : Fin (Module.finrank ℂ E)) : ℂ := (2 * h₀.isSymmetric.eigenvalues rfl i - 1 : ℝ)
  have heigen (i) : A (b i) = (h₀.isSymmetric.eigenvalues rfl i : ℂ) • b i :=
    h₀.isSymmetric.apply_eigenvectorBasis rfl i
  have hupper (i) : h₀.isSymmetric.eigenvalues rfl i ≤ 1 := by
    have h := (le_def.mp h₁).inner_nonneg_right (b i)
    have hb : inner ℂ (b i) (b i) = 1 := by simp [inner_self_eq_norm_sq_to_K]
    simp only [LinearMap.sub_apply, one_apply_eq_self, inner_sub_right,
      heigen, inner_smul_right, hb, mul_one] at h
    exact_mod_cast (sub_nonneg.mp h)
  apply opNorm_le_one_of_diagonal b _ c
  · intro i
    simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
      heigen]
    simp [c, sub_smul, add_smul, two_mul]
  · intro i
    rw [show c i = ((2 * h₀.isSymmetric.eigenvalues rfl i - 1 : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h₀.nonneg_eigenvalues rfl i, hupper i]

/-- A trace-zero operator paired with an effect is bounded by half its trace norm. -/
lemma abs_re_trace_mul_le_half_traceNorm {A B : E →ₗ[ℂ] E}
    (htr : trace ℂ E A = 0) (hB₀ : B.IsPositive) (hB₁ : B ≤ 1) :
    |(trace ℂ E (B * A)).re| ≤ traceNorm A / 2 := by
  have h := norm_trace_mul_le A (B + B - 1)
  have hb := opNorm_add_self_sub_one_le hB₀ hB₁
  have hbound : ‖trace ℂ E ((B + B - 1) * A)‖ ≤ traceNorm A :=
    h.trans (mul_le_of_le_one_left (traceNorm_nonneg A) hb)
  have hr := (Complex.abs_re_le_norm (trace ℂ E ((B + B - 1) * A))).trans hbound
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, htr, sub_zero,
    Complex.add_re] at hr
  rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
  linarith

end

end LinearMap
