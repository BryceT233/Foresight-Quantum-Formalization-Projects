/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-
Physlib reference for the nonzero spectra of the two marginals.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/Entropy/VonNeumann.lean

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/SchmidtDecomposition.lean: a predicate for a specified Schmidt decomposition.
AxQM/Postulates/API/SchmidtReducedSpectrum.lean: marginal formulas for a given decomposition.
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/
module

public import FQFP.CQM.Qudit.State.Composite.Pure
import Mathlib.Algebra.Order.Group.Multiset

/-!
# Schmidt decomposition

Schmidt vectors are obtained by contracting a bipartite vector against an eigenbasis of
its left marginal. Only positive eigenvalues are retained, so both Schmidt families are
orthonormal even for singular states and systems of different dimensions.

The nonzero spectra of the two marginals agree as multisets. The rectangular-matrix
proof adapts the characteristic-polynomial argument in physlib's
`QuantumInfo/Entropy/VonNeumann.lean`, revision `76e1b4f0171d27a0d35334a633263a40ecf24fd5`.

## Main definitions and results

* `Qudit.UnitState.schmidtCoefficient`: positive square roots of the marginal eigenvalues.
* `Qudit.UnitState.schmidt_decomposition`: expansion in orthonormal left and right Schmidt vectors.
* `Qudit.UnitState.exists_schmidt_decomposition`: a finite-indexed Schmidt decomposition.
* `Qudit.Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft`: the pure marginals have
  equal nonzero spectra with multiplicities.
-/

@[expose] public section

open CategoryTheory MonoidalCategory DaggerCategory
open scoped TensorProduct

namespace Qudit.UnitState

noncomputable section

variable {H K : Qudit}

/-- Contract the left leg of a bipartite vector against a specified vector. -/
def contractLeft (ψ : UnitState (H ⊗ K)) (x : H.state) : K.state :=
  (TensorProduct.mk ℂ H.state K.state x).adjoint ψ.val

/-- Contraction is characterized by its inner products on the remaining subsystem. -/
lemma inner_contractLeft (ψ : UnitState (H ⊗ K)) (x : H.state) (y : K.state) :
    inner ℂ y (ψ.contractLeft x) = inner ℂ (x ⊗ₜ[ℂ] y) ψ.val :=
  LinearMap.adjoint_inner_right _ _ _

/-- Expansion of a bipartite vector along any left orthonormal basis. -/
lemma sum_tmul_contractLeft (ψ : UnitState (H ⊗ K)) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.state) :
    ∑ i, b i ⊗ₜ[ℂ] ψ.contractLeft (b i) = ψ.val := by
  classical
  apply InnerProductSpace.ext_inner_left_basis
    (b.tensorProduct (stdOrthonormalBasis ℂ K.state)).toBasis
  rintro ⟨i, j⟩
  simp [inner_sum,
    TensorProduct.inner_tmul (𝕜 := ℂ) (E := H.state) (F := K.state),
    b.inner_eq_ite, inner_contractLeft]

/-- Inner products of contractions are matrix coefficients of the left marginal. -/
lemma inner_contractLeft_contractLeft (ψ : UnitState (H ⊗ K)) (x y : H.state) :
    inner ℂ (ψ.contractLeft x) (ψ.contractLeft y) =
      inner ℂ y ((Density.pure ψ).partialTraceRight.op x) := by
  simp only [Density.op_partialTraceRight, Density.op_pure, Operator.inner_partialTraceRight_outer,
    contractLeft]

/-- Contractions against marginal eigenvectors are orthogonal, with squared norm the eigenvalue. -/
lemma inner_contractLeft_eigenbasis (ψ : UnitState (H ⊗ K))
    (i j : Fin (Module.finrank ℂ H.state)) :
    inner ℂ (ψ.contractLeft ((Density.pure ψ).partialTraceRight.eigenbasis i))
      (ψ.contractLeft ((Density.pure ψ).partialTraceRight.eigenbasis j)) =
      if i = j then ((Density.pure ψ).partialTraceRight.eigenvalue i : ℂ) else 0 := by
  classical
  rw [inner_contractLeft_contractLeft, Density.apply_eigenbasis, inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  split_ifs with h h <;> simp_all

/-- The labels with strictly positive Schmidt coefficients. -/
abbrev SchmidtIndex (ψ : UnitState (H ⊗ K)) :=
  (Density.pure ψ).partialTraceRight.PositiveEigenIndex

/-- A strictly positive Schmidt coefficient, the square root of a marginal eigenvalue. -/
def schmidtCoefficient (ψ : UnitState (H ⊗ K)) (i : ψ.SchmidtIndex) : ℝ :=
  Real.sqrt ((Density.pure ψ).partialTraceRight.eigenvalue i.val)

/-- A left Schmidt vector, taken from the left marginal's eigenbasis. -/
def schmidtLeft (ψ : UnitState (H ⊗ K)) (i : ψ.SchmidtIndex) : H.state :=
  (Density.pure ψ).partialTraceRight.eigenbasis i.val

/-- The normalized contraction giving the corresponding right Schmidt vector. -/
def schmidtRight (ψ : UnitState (H ⊗ K)) (i : ψ.SchmidtIndex) : K.state :=
  (ψ.schmidtCoefficient i : ℂ)⁻¹ • ψ.contractLeft (ψ.schmidtLeft i)

/-- All retained Schmidt coefficients are strictly positive. -/
lemma schmidtCoefficient_pos (ψ : UnitState (H ⊗ K)) (i : ψ.SchmidtIndex) :
    0 < ψ.schmidtCoefficient i := Real.sqrt_pos.mpr i.property

/-- Squared Schmidt coefficients are the positive eigenvalues of the left marginal. -/
lemma sq_schmidtCoefficient (ψ : UnitState (H ⊗ K)) (i : ψ.SchmidtIndex) :
    ψ.schmidtCoefficient i ^ 2 = (Density.pure ψ).partialTraceRight.eigenvalue i.val :=
  Real.sq_sqrt (le_of_lt i.property)

/-- The left Schmidt family is orthonormal. -/
lemma orthonormal_schmidtLeft (ψ : UnitState (H ⊗ K)) :
    Orthonormal ℂ ψ.schmidtLeft :=
  (Density.pure ψ).partialTraceRight.eigenbasis.orthonormal.comp _ Subtype.val_injective

/-- The right Schmidt family is orthonormal. -/
lemma orthonormal_schmidtRight (ψ : UnitState (H ⊗ K)) :
    Orthonormal ℂ ψ.schmidtRight := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [schmidtRight, schmidtLeft, inner_smul_left, inner_smul_right,
    inner_contractLeft_eigenbasis, map_inv₀, Complex.conj_ofReal]
  by_cases h : i = j
  · subst j
    have hc : (ψ.schmidtCoefficient i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (ψ.schmidtCoefficient_pos i))
    have hs : ((Density.pure ψ).partialTraceRight.eigenvalue i.val : ℂ) =
        (ψ.schmidtCoefficient i : ℂ) ^ 2 := by
      exact_mod_cast (ψ.sq_schmidtCoefficient i).symm
    simp only [ite_true, hs]
    field_simp
  · have hv : i.val ≠ j.val := fun hij => h (Subtype.ext hij)
    simp [h, hv]

/-- A zero marginal eigenvalue contributes no contraction vector. -/
lemma contractLeft_eigenbasis_eq_zero (ψ : UnitState (H ⊗ K))
    (i : Fin (Module.finrank ℂ H.state))
    (hi : (Density.pure ψ).partialTraceRight.eigenvalue i = 0) :
    ψ.contractLeft ((Density.pure ψ).partialTraceRight.eigenbasis i) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_contractLeft_eigenbasis, ite_eq_left rfl, hi, Complex.ofReal_zero]

/-- Multiplying a right Schmidt vector by its coefficient recovers the contraction. -/
lemma schmidtCoefficient_smul_schmidtRight (ψ : UnitState (H ⊗ K))
    (i : ψ.SchmidtIndex) :
    (ψ.schmidtCoefficient i : ℂ) • ψ.schmidtRight i =
      ψ.contractLeft (ψ.schmidtLeft i) := by
  have hc : (ψ.schmidtCoefficient i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (ψ.schmidtCoefficient_pos i))
  simp [schmidtRight, smul_smul, hc]

/-- Schmidt decomposition of a bipartite unit vector, with no zero coefficients. -/
lemma schmidt_decomposition (ψ : UnitState (H ⊗ K)) :
    ψ.val = ∑ i : ψ.SchmidtIndex,
      (ψ.schmidtCoefficient i : ℂ) • (ψ.schmidtLeft i ⊗ₜ[ℂ] ψ.schmidtRight i) := by
  classical
  simp_rw [← TensorProduct.tmul_smul, schmidtCoefficient_smul_schmidtRight]
  simp only [schmidtLeft]
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun i => 0 < (Density.pure ψ).partialTraceRight.eigenvalue i)) (by simp)
    (fun i => (Density.pure ψ).partialTraceRight.eigenbasis i ⊗ₜ[ℂ]
      ψ.contractLeft ((Density.pure ψ).partialTraceRight.eigenbasis i)), Finset.sum_filter]
  rw [← ψ.sum_tmul_contractLeft (Density.pure ψ).partialTraceRight.eigenbasis]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · have hz : (Density.pure ψ).partialTraceRight.eigenvalue i = 0 :=
      le_antisymm (le_of_not_gt hi) ((Density.pure ψ).partialTraceRight.eigenvalue_nonneg i)
    rw [ψ.contractLeft_eigenbasis_eq_zero i hz, TensorProduct.tmul_zero]

/-- Local isometries mapping corresponding Schmidt vectors to each other carry the source
state to the target state when the corresponding coefficients agree. -/
lemma eq_map_of_schmidt {H' K' : Qudit} (ψ : UnitState (H ⊗ K)) (φ : UnitState (H' ⊗ K'))
    (f : H ⟶ H') (g : K ⟶ K') [IsIsometry f] [IsIsometry g] (e : ψ.SchmidtIndex ≃ φ.SchmidtIndex)
    (hc : ∀ i, φ.schmidtCoefficient (e i) = ψ.schmidtCoefficient i)
    (hl : ∀ i, f (ψ.schmidtLeft i) = φ.schmidtLeft (e i))
    (hr : ∀ i, g (ψ.schmidtRight i) = φ.schmidtRight (e i)) :
    φ = ψ.map (f ⊗ₘ g) := by
  apply Subtype.ext
  change φ.val = (f ⊗ₘ g).hom ψ.val
  rw [ψ.schmidt_decomposition, map_sum, φ.schmidt_decomposition,
    ← e.sum_comp (fun i => (φ.schmidtCoefficient i : ℂ) • (φ.schmidtLeft i ⊗ₜ[ℂ] φ.schmidtRight i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hc]
  change _ = (ψ.schmidtCoefficient i : ℂ) • (f (ψ.schmidtLeft i) ⊗ₜ[ℂ] g (ψ.schmidtRight i))
  rw [hl, hr]

/-- The squared Schmidt coefficients form a probability distribution. -/
lemma sum_sq_schmidtCoefficient (ψ : UnitState (H ⊗ K)) :
    ∑ i : ψ.SchmidtIndex, ψ.schmidtCoefficient i ^ 2 = 1 := by
  classical
  simp_rw [sq_schmidtCoefficient]
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun i => 0 < (Density.pure ψ).partialTraceRight.eigenvalue i)) (by simp), Finset.sum_filter]
  convert (Density.pure ψ).partialTraceRight.sum_eigenvalue using 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · exact (le_antisymm (le_of_not_gt hi)
      ((Density.pure ψ).partialTraceRight.eigenvalue_nonneg i)).symm

section Decomposition

variable {ι : Type*} [Fintype ι]

/-- A reduced Schmidt decomposition with specified coefficients and local vector families. -/
structure IsSchmidtDecomposition (ψ : UnitState (H ⊗ K)) (s : ι → ℝ)
    (u : ι → H.state) (v : ι → K.state) : Prop where
  /-- All listed coefficients are strictly positive. -/
  positive : ∀ i, 0 < s i
  /-- The left vectors are orthonormal. -/
  orthonormal_left : Orthonormal ℂ u
  /-- The right vectors are orthonormal. -/
  orthonormal_right : Orthonormal ℂ v
  /-- The squared Schmidt coefficients sum to one. -/
  sum_sq : ∑ i, s i ^ 2 = 1
  /-- The weighted sum of product vectors gives the state vector. -/
  expansion : ψ.val = ∑ i, (s i : ℂ) • (u i ⊗ₜ[ℂ] v i)

variable {ψ : UnitState (H ⊗ K)} {s : ι → ℝ} {u : ι → H.state} {v : ι → K.state}

/-- Swapping the two subsystems exchanges the families in a Schmidt decomposition. -/
lemma IsSchmidtDecomposition.swap (h : ψ.IsSchmidtDecomposition s u v) :
    ψ.swap.IsSchmidtDecomposition s v u := by
  refine ⟨h.positive, h.orthonormal_right, h.orthonormal_left, h.sum_sq, ?_⟩
  change TensorProduct.comm ℂ H.state K.state ψ.val = _
  simp only [h.expansion, map_sum, map_smul, TensorProduct.comm_tmul]

/-- Tracing out the right vectors leaves the left projectors with squared Schmidt weights. -/
lemma IsSchmidtDecomposition.op_partialTraceRight (h : ψ.IsSchmidtDecomposition s u v) :
    (Density.pure ψ).partialTraceRight.op = ∑ i, ((s i : ℂ) ^ 2) • Operator.outer (u i) (u i) := by
  classical
  simp only [Density.op_partialTraceRight, Density.op_pure, h.expansion, TensorProduct.smul_tmul',
    Operator.outer_sum_left (H := H ⊗ K), Operator.outer_sum_right (H := H ⊗ K),
    ← Operator.tensor_outer (H := H) (K := K), map_sum, Operator.partialTraceRight_tensor,
    Operator.trace_outer (H := K), orthonormal_iff_ite.mp h.orthonormal_right]
  simp only [ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq',
    Operator.outer_smul_self (H := H), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (h.positive _)]

/-- Tracing out the left vectors leaves the right projectors with squared Schmidt weights. -/
lemma IsSchmidtDecomposition.op_partialTraceLeft (h : ψ.IsSchmidtDecomposition s u v) :
    (Density.pure ψ).partialTraceLeft.op = ∑ i, ((s i : ℂ) ^ 2) • Operator.outer (v i) (v i) := by
  rw [← Density.partialTraceRight_pure_swap]
  exact h.swap.op_partialTraceRight

end Decomposition

/-- The positive marginal eigenvalues and their Schmidt vectors give a reduced decomposition. -/
lemma isSchmidtDecomposition (ψ : UnitState (H ⊗ K)) :
    ψ.IsSchmidtDecomposition ψ.schmidtCoefficient ψ.schmidtLeft ψ.schmidtRight :=
  ⟨ψ.schmidtCoefficient_pos, ψ.orthonormal_schmidtLeft, ψ.orthonormal_schmidtRight,
    ψ.sum_sq_schmidtCoefficient, ψ.schmidt_decomposition⟩

/-- A Schmidt decomposition indexed by `Fin r`, with positive coefficients and orthonormal
families on both sides. The coefficients have squared sum one. -/
theorem exists_schmidt_decomposition (ψ : UnitState (H ⊗ K)) :
    ∃ (r : ℕ) (s : Fin r → ℝ) (u : Fin r → H.state) (v : Fin r → K.state),
      (∀ i, 0 < s i) ∧ Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (∑ i, s i ^ 2 = 1) ∧ ψ.val = ∑ i, (s i : ℂ) • (u i ⊗ₜ[ℂ] v i) := by
  classical
  let e := (Fintype.equivFin ψ.SchmidtIndex).symm
  refine ⟨_, ψ.schmidtCoefficient ∘ e, ψ.schmidtLeft ∘ e, ψ.schmidtRight ∘ e,
    fun i => ψ.schmidtCoefficient_pos (e i),
    ψ.orthonormal_schmidtLeft.comp e e.injective,
    ψ.orthonormal_schmidtRight.comp e e.injective, ?_, ?_⟩
  · dsimp only [Function.comp_apply]
    rw [e.sum_comp (fun i => ψ.schmidtCoefficient i ^ 2)]
    exact ψ.sum_sq_schmidtCoefficient
  · dsimp only [Function.comp_apply]
    rw [e.sum_comp (fun i => (ψ.schmidtCoefficient i : ℂ) •
      (ψ.schmidtLeft i ⊗ₜ[ℂ] ψ.schmidtRight i))]
    exact ψ.schmidt_decomposition

end

end Qudit.UnitState

namespace Qudit

noncomputable section

variable {H K : Qudit} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rectangular coefficient matrix of a bipartite pure state in local orthonormal bases. -/
def UnitState.coefficientMatrix (ψ : UnitState (H ⊗ K))
    (b : OrthonormalBasis ι ℂ H.state) (c : OrthonormalBasis κ ℂ K.state) : Matrix ι κ ℂ :=
  fun i j => inner ℂ (b i ⊗ₜ[ℂ] c j) ψ.val

/-- The left marginal is the coefficient matrix times its conjugate transpose. -/
lemma Density.toMatrix_partialTraceRight_pure [DecidableEq ι] (ψ : UnitState (H ⊗ K))
    (b : OrthonormalBasis ι ℂ H.state) (c : OrthonormalBasis κ ℂ K.state) :
    (pure ψ).partialTraceRight.toMatrix b =
      ψ.coefficientMatrix b c * (ψ.coefficientMatrix b c).conjTranspose := by
  classical
  ext i j
  rw [Density.toMatrix, LinearMap.toMatrixOrthonormal_apply_apply,
    op_partialTraceRight, Operator.inner_partialTraceRight c]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UnitState.coefficientMatrix,
    pure_apply, inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [← starRingEnd_apply, inner_conj_symm ψ.val (b j ⊗ₜ[ℂ] c k)]
  exact mul_comm _ _

/-- The right marginal is the transpose of the reverse coefficient Gram matrix. -/
lemma Density.toMatrix_partialTraceLeft_pure [DecidableEq κ] (ψ : UnitState (H ⊗ K))
    (b : OrthonormalBasis ι ℂ H.state) (c : OrthonormalBasis κ ℂ K.state) :
    (pure ψ).partialTraceLeft.toMatrix c =
      ((ψ.coefficientMatrix b c).conjTranspose * ψ.coefficientMatrix b c).transpose := by
  classical
  ext i j
  rw [Density.toMatrix, LinearMap.toMatrixOrthonormal_apply_apply,
    op_partialTraceLeft, Operator.inner_partialTraceLeft b]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    UnitState.coefficientMatrix, pure_apply, inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [← starRingEnd_apply, inner_conj_symm ψ.val (b k ⊗ₜ[ℂ] c j)]

private lemma nonzero_roots_mul_comm [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    (A * B).charpoly.roots.filter (· ≠ 0) = (B * A).charpoly.roots.filter (· ≠ 0) := by
  have h := congrArg (fun p : Polynomial ℂ => p.roots.filter (· ≠ 0))
    (A.charpoly_mul_comm' B)
  simpa [Polynomial.roots_mul, Matrix.charpoly_monic, Polynomial.Monic.ne_zero,
    Multiset.filter_nsmul, Multiset.filter_singleton] using h

/-- The two marginals of a pure state have identical nonzero spectra, including multiplicities.
Their zero eigenvalues can have different multiplicities when the subsystem dimensions differ. -/
lemma Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft
    (ψ : UnitState (H ⊗ K)) :
    (pure ψ).partialTraceRight.nonzeroEigenvalues =
      (pure ψ).partialTraceLeft.nonzeroEigenvalues := by
  classical
  apply Multiset.map_injective Complex.ofReal_injective
  let b := stdOrthonormalBasis ℂ H.state
  let c := stdOrthonormalBasis ℂ K.state
  rw [← roots_charpoly_toMatrix_filter_ne_zero _ b, ← roots_charpoly_toMatrix_filter_ne_zero _ c,
    toMatrix_partialTraceRight_pure ψ b c, toMatrix_partialTraceLeft_pure ψ b c,
    Matrix.charpoly_transpose]
  exact nonzero_roots_mul_comm _ _

/-- The marginal nonzero spectra agree for any density operator known to be pure. -/
lemma Density.IsPure.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft
    {ρ : Density (H ⊗ K)} (hρ : ρ.IsPure) :
    ρ.partialTraceRight.nonzeroEigenvalues = ρ.partialTraceLeft.nonzeroEigenvalues := by
  obtain ⟨ψ, rfl⟩ := hρ
  exact Density.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft ψ

end

end Qudit
