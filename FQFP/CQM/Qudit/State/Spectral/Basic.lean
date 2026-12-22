/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa
-/

/-
Physlib reference for the spectrum and spectral ensemble of a density state.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/States/Mixed/MState.lean

QuantumInfo/States/Ensemble.lean
Copyright (c) 2025 Leonardo A Lessa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo A Lessa

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Ensemble
public import FQFP.LinearAlgebra.Charpoly.NonzeroRoots

/-!
# Spectral ensembles

The eigenvalues of a density operator form a probability distribution on an orthonormal
eigenbasis. Its pure-state ensemble mixes back to the original density operator, including
singular states and zero eigenvalues. This is the coordinate-free counterpart of physlib's
`Ensemble.spectral_ensemble` and `Ensemble.spectral_ensemble_mix`.

## Main definitions and results

* `Qudit.Density.eigenvalue`: ordered eigenvalues with multiplicities.
* `Qudit.Density.expectation_eq_sum_eigenvalue_mul_re_inner`: expectations in the eigenbasis.
* `Qudit.Density.spectralEnsemble`: the pure eigenstates weighted by their eigenvalues.
* `Qudit.Density.mix_spectralEnsemble`: the spectral ensemble recovers the density.
* `Qudit.Density.card_positiveEigenIndex`: positive spectral labels count the operator rank.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit.Density

noncomputable section

variable {H : Qudit}

/-- The eigenvalues of a density operator, in decreasing order and with multiplicities. -/
def eigenvalue (ρ : Density H) : Fin (Module.finrank ℂ H.state) → ℝ :=
  ρ.positive.isSymmetric.eigenvalues rfl

/-- An orthonormal eigenbasis of a density operator. -/
def eigenbasis (ρ : Density H) :
    OrthonormalBasis (Fin (Module.finrank ℂ H.state)) ℂ H.state :=
  ρ.positive.isSymmetric.eigenvectorBasis rfl

/-- A density operator acts diagonally on its eigenbasis. -/
lemma apply_eigenbasis (ρ : Density H) (i : Fin (Module.finrank ℂ H.state)) :
    ρ.op (ρ.eigenbasis i) = (ρ.eigenvalue i : ℂ) • ρ.eigenbasis i :=
  ρ.positive.isSymmetric.apply_eigenvectorBasis rfl i

/-- The expectation is the eigenvalue-weighted sum of the real diagonal entries of an operator. -/
lemma expectation_eq_sum_eigenvalue_mul_re_inner (ρ : Density H) (A : Operator H) :
    ρ.expectation A = ∑ i, ρ.eigenvalue i * (inner ℂ (ρ.eigenbasis i) (A (ρ.eigenbasis i))).re := by
  rw [expectation, expectationComplex, Operator.trace, LinearMap.trace_eq_sum_inner _ ρ.eigenbasis]
  simp only [mul_apply_eq_comp, apply_eigenbasis, map_smul, inner_smul_right, Complex.re_sum,
    Complex.re_ofReal_mul]

/-- Tensoring eigenvectors with real eigenvalues multiplies the eigenvalues. -/
lemma _root_.Qudit.Operator.tensor_apply_of_eigenvectors {K : Qudit}
    {A : Operator H} {B : Operator K} {x : H.state} {y : K.state} {a b : ℝ}
    (hx : A x = (a : ℂ) • x) (hy : B y = (b : ℂ) • y) :
    Operator.tensor A B (x ⊗ₜ[ℂ] y) = (↑(a * b) : ℂ) • (x ⊗ₜ[ℂ] y) := by
  rw [Operator.tensor_apply, hx, hy, TensorProduct.smul_tmul_smul, Complex.ofReal_mul]

/-- Product eigenbases diagonalize tensor products of density operators. -/
lemma tensor_apply_eigenbasis {K : Qudit} (ρ : Density H) (σ : Density K)
    (i : Fin (Module.finrank ℂ H.state) × Fin (Module.finrank ℂ K.state)) :
    (ρ.tensor σ).op ((ρ.eigenbasis.tensorProduct σ.eigenbasis) i) =
      (↑(ρ.eigenvalue i.1 * σ.eigenvalue i.2) : ℂ) •
        (ρ.eigenbasis.tensorProduct σ.eigenbasis) i := by
  rcases i with ⟨i, j⟩
  rw [op_tensor, OrthonormalBasis.tensorProduct_apply]
  exact Operator.tensor_apply_of_eigenvectors (ρ.apply_eigenbasis i) (σ.apply_eigenbasis j)

/-- All eigenvalues of a density operator are nonnegative. -/
lemma eigenvalue_nonneg (ρ : Density H) (i : Fin (Module.finrank ℂ H.state)) :
    0 ≤ ρ.eigenvalue i := ρ.positive.nonneg_eigenvalues rfl i

/-- The spectral decomposition as a sum of weighted orthogonal rank-one projections. -/
lemma op_eq_sum_eigenvalue_smul_outer (ρ : Density H) :
    ρ.op = ∑ i, (ρ.eigenvalue i : ℂ) •
      Operator.outer (ρ.eigenbasis i) (ρ.eigenbasis i) := by
  rw [← Operator.sum_outer_basis ρ.eigenbasis ρ.op]
  simp only [apply_eigenbasis, Operator.outer_smul_left]

/-- The eigenvalues of a density operator sum to one. -/
lemma sum_eigenvalue (ρ : Density H) : ∑ i, ρ.eigenvalue i = 1 := by
  have h := ρ.trace_one
  rw [ρ.op_eq_sum_eigenvalue_smul_outer] at h
  have hb (i) : inner ℂ (ρ.eigenbasis i) (ρ.eigenbasis i) = 1 :=
    inner_self_eq_one_of_norm_eq_one (ρ.eigenbasis.norm_eq_one i)
  simp only [map_sum, map_smul, Operator.trace_outer, hb, smul_eq_mul, mul_one,
    ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- Every eigenvalue of a density operator is at most one. -/
lemma eigenvalue_le_one (ρ : Density H) (i : Fin (Module.finrank ℂ H.state)) :
    ρ.eigenvalue i ≤ 1 := by
  rw [← ρ.sum_eigenvalue]
  exact Finset.single_le_sum (fun j _ => ρ.eigenvalue_nonneg j) (Finset.mem_univ i)

/-- Any orthonormal diagonalization gives the same eigenvalues with multiplicities. -/
lemma _root_.Qudit.Operator.eigenvalues_eq_of_eigenbasis {ι : Type*} [Fintype ι]
    {A : Operator H} (hA : A.IsSymmetric)
    (b : OrthonormalBasis ι ℂ H.state) (w : ι → ℝ)
    (hw : ∀ i, A (b i) = (w i : ℂ) • b i) :
    Finset.univ.val.map (hA.eigenvalues rfl) = Finset.univ.val.map w := by
  classical
  apply Multiset.map_injective Complex.ofReal_injective
  have hm : LinearMap.toMatrix b.toBasis b.toBasis A =
      Matrix.diagonal (fun i => (w i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (A (b j)) i = _
    rw [b.repr_apply_apply, hw, inner_smul_right, b.inner_eq_ite]
    by_cases hij : i = j <;> simp [hij]
  have hr := hA.roots_charpoly_eq_eigenvalues rfl
  change A.charpoly.roots = Finset.univ.val.map (Complex.ofReal ∘ (hA.eigenvalues rfl)) at hr
  simp only [Multiset.map_map]
  rw [← hr, ← LinearMap.charpoly_toMatrix A b.toBasis, hm, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp

/-- Any orthonormal diagonalization gives the same eigenvalues with multiplicities. -/
lemma eigenvalues_eq_of_eigenbasis {ι : Type*} [Fintype ι] (ρ : Density H)
    (b : OrthonormalBasis ι ℂ H.state) (w : ι → ℝ)
    (hw : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    Finset.univ.val.map ρ.eigenvalue = Finset.univ.val.map w :=
  Operator.eigenvalues_eq_of_eigenbasis ρ.positive.isSymmetric b w hw

/-- Spectral sums can be evaluated using any orthonormal diagonalization. -/
lemma sum_eigenvalue_eq_of_eigenbasis {ι : Type*} [Fintype ι] (ρ : Density H)
    (b : OrthonormalBasis ι ℂ H.state) (w : ι → ℝ)
    (hw : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) (f : ℝ → ℝ) :
    ∑ i, f (ρ.eigenvalue i) = ∑ i, f (w i) := by
  have h := congrArg (fun s : Multiset ℝ => (s.map f).sum)
    (ρ.eigenvalues_eq_of_eigenbasis b w hw)
  simpa only [Finset.sum, Multiset.map_map, Function.comp_def] using h

/-- The nonzero eigenvalues of a density operator, retaining their multiplicities. -/
def nonzeroEigenvalues (ρ : Density H) : Multiset ℝ :=
  (Finset.univ.val.map ρ.eigenvalue).filter (· ≠ 0)

private lemma sum_eq_sum_nonzero {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    ∑ i, f (w i) = (((Finset.univ.val.map w).filter (· ≠ 0)).map f).sum := by
  classical
  simp only [Multiset.filter_map, Multiset.map_map]
  change (∑ i, f (w i)) = ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), f (w i)
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi h => by
    simp only [Finset.mem_filter, hi, true_and, not_not] at h
    rw [h, hf]).symm

/-- A spectral sum of a function vanishing at zero uses only the nonzero spectrum. -/
lemma sum_eigenvalue_eq_sum_nonzeroEigenvalues (ρ : Density H) (f : ℝ → ℝ)
    (hf : f 0 = 0) : ∑ i, f (ρ.eigenvalue i) = (ρ.nonzeroEigenvalues.map f).sum :=
  sum_eq_sum_nonzero ρ.eigenvalue f hf

/-- The eigenbasis labels with strictly positive eigenvalues. -/
abbrev PositiveEigenIndex (ρ : Density H) :=
  {i : Fin (Module.finrank ℂ H.state) // 0 < ρ.eigenvalue i}

/-- Enumerating the positive eigenbasis labels gives the nonzero spectrum with multiplicities. -/
lemma map_positiveEigenIndex_eigenvalue (ρ : Density H) :
    Finset.univ.val.map (fun i : ρ.PositiveEigenIndex => ρ.eigenvalue i.val) =
      ρ.nonzeroEigenvalues := by
  classical
  change Finset.univ.val.map (Subtype.restrict _ ρ.eigenvalue) = _
  rw [Finset.univ_val_map_subtype_restrict, nonzeroEigenvalues, Multiset.filter_map]
  congr 1
  change (Finset.univ.filter _).val = (Finset.univ.filter _).val
  congr 1
  apply Finset.filter_congr
  intro i _
  exact (ρ.eigenvalue_nonneg i).lt_iff_ne.trans ne_comm

/-- Positive eigenbasis labels count the nonzero eigenvalues with multiplicity. -/
lemma card_positiveEigenIndex_eq_card_nonzeroEigenvalues (ρ : Density H) :
    Fintype.card ρ.PositiveEigenIndex = ρ.nonzeroEigenvalues.card := by
  rw [← ρ.map_positiveEigenIndex_eigenvalue, Multiset.card_map]
  rfl

/-- The number of nonzero eigenvalues, with multiplicity, is the operator's rank. -/
lemma card_nonzeroEigenvalues (ρ : Density H) :
    ρ.nonzeroEigenvalues.card = Module.finrank ℂ (LinearMap.range ρ.op) := by
  classical
  have hz := ρ.positive.isSymmetric.card_filter_eigenvalues_eq rfl (0 : ℂ)
  change (Finset.univ.filter (fun i => (ρ.eigenvalue i : ℂ) = 0)).card =
    Module.finrank ℂ (Module.End.eigenspace ρ.op 0) at hz
  simp only [Complex.ofReal_eq_zero] at hz
  rw [Module.End.eigenspace_zero] at hz
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => ρ.eigenvalue i = 0)
  have hr := ρ.op.finrank_range_add_finrank_ker
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  simp only [nonzeroEigenvalues, Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter (fun i => ρ.eigenvalue i ≠ 0)).card = _
  lia

/-- The positive spectral subspace has as many eigenbasis labels as the operator's rank. -/
lemma card_positiveEigenIndex (ρ : Density H) :
    Fintype.card ρ.PositiveEigenIndex = Module.finrank ℂ (LinearMap.range ρ.op) := by
  rw [card_positiveEigenIndex_eq_card_nonzeroEigenvalues, card_nonzeroEigenvalues]

/-- The spectral decomposition restricted to positive eigenvalues discards only zero terms. -/
lemma op_eq_sum_positiveEigenvalue_smul_outer (ρ : Density H) :
    ρ.op = ∑ i : ρ.PositiveEigenIndex, (ρ.eigenvalue i.val : ℂ) •
      Operator.outer (ρ.eigenbasis i.val) (ρ.eigenbasis i.val) := by
  classical
  rw [ρ.op_eq_sum_eigenvalue_smul_outer,
    ← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < ρ.eigenvalue i)) (by simp)
      (fun i => (ρ.eigenvalue i : ℂ) • Operator.outer (ρ.eigenbasis i) (ρ.eigenbasis i)),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · have hz : ρ.eigenvalue i = 0 := le_antisymm (le_of_not_gt hi) (ρ.eigenvalue_nonneg i)
    simp only [hz, Complex.ofReal_zero, zero_smul]

private lemma roots_eq_map_nonzero {A : Operator H} (hA : A.IsSymmetric) :
    A.charpoly.roots.filter (· ≠ 0) =
      ((Finset.univ.val.map (hA.eigenvalues rfl)).filter (· ≠ 0)).map Complex.ofReal := by
  classical
  rw [hA.roots_charpoly_eq_eigenvalues rfl]
  change (Finset.univ.val.map (Complex.ofReal ∘ hA.eigenvalues rfl)).filter (· ≠ 0) = _
  rw [← Multiset.map_map]
  simp only [Multiset.filter_map, Function.comp_def, Complex.ofReal_ne_zero]

/-- The nonzero characteristic roots are the complex images of the nonzero eigenvalues. -/
lemma roots_charpoly_filter_ne_zero (ρ : Density H) :
    ρ.op.charpoly.roots.filter (· ≠ 0) = ρ.nonzeroEigenvalues.map Complex.ofReal :=
  roots_eq_map_nonzero ρ.positive.isSymmetric

/-- Isometric conjugation preserves nonzero eigenvalues with multiplicity. -/
lemma _root_.Qudit.Operator.nonzeroEigenvalues_conj {K : Qudit} {A : Operator H}
    (hA : A.IsSymmetric) (V : H ⟶ K) [IsIsometry V] {B : Operator K} (hB : B.IsSymmetric)
    (h : B = V.hom ∘ₗ A ∘ₗ V.hom.adjoint) :
    (Finset.univ.val.map (hB.eigenvalues rfl)).filter (· ≠ 0) =
      (Finset.univ.val.map (hA.eigenvalues rfl)).filter (· ≠ 0) := by
  apply Multiset.map_injective Complex.ofReal_injective
  rw [← roots_eq_map_nonzero hB, ← roots_eq_map_nonzero hA, h,
    LinearMap.nonzero_roots_charpoly_comp_comm, LinearMap.comp_assoc,
    hom_adjoint_comp_of_isIsometry, LinearMap.comp_id]

/-- Spectral sums ignoring zero are invariant under isometric conjugation, without normalization. -/
lemma _root_.Qudit.Operator.sum_eigenvalues_conj {K : Qudit} {A : Operator H}
    (hA : A.IsSymmetric) (V : H ⟶ K) [IsIsometry V] {B : Operator K} (hB : B.IsSymmetric)
    (h : B = V.hom ∘ₗ A ∘ₗ V.hom.adjoint) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (hB.eigenvalues rfl i) = ∑ i, f (hA.eigenvalues rfl i) := by
  rw [sum_eq_sum_nonzero _ f hf, sum_eq_sum_nonzero _ f hf,
    Operator.nonzeroEigenvalues_conj hA V hB h]

/-- An isometric embedding only adds zero eigenvalues. -/
lemma nonzeroEigenvalues_map_isometry {K : Qudit} (ρ : Density H) (V : H ⟶ K) [IsIsometry V] :
    (ρ.map V).nonzeroEigenvalues = ρ.nonzeroEigenvalues :=
  Operator.nonzeroEigenvalues_conj ρ.positive.isSymmetric V (ρ.map V).positive.isSymmetric rfl

/-- The nonzero characteristic roots of any orthonormal coordinate matrix give the spectrum. -/
lemma roots_charpoly_toMatrix_filter_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Density H) (b : OrthonormalBasis ι ℂ H.state) :
    (ρ.toMatrix b).charpoly.roots.filter (· ≠ 0) = ρ.nonzeroEigenvalues.map Complex.ofReal := by
  change (LinearMap.toMatrix b.toBasis b.toBasis ρ.op).charpoly.roots.filter (· ≠ 0) = _
  rw [LinearMap.charpoly_toMatrix, ρ.roots_charpoly_filter_ne_zero]

/-- The spectral probability distribution; zero eigenvalues are retained. -/
def spectrum (ρ : Density H) : Convexity.StdSimplex ℝ (Fin (Module.finrank ℂ H.state)) :=
  (Ensemble.ofWeights ρ.eigenvalue ρ.eigenvalue_nonneg ρ.sum_eigenvalue
    (fun i => pure (UnitState.ofBasis ρ.eigenbasis i))).distribution

/-- The spectral ensemble consists of the pure eigenstates with their eigenvalue weights. -/
def spectralEnsemble (ρ : Density H) : Ensemble H (Fin (Module.finrank ℂ H.state)) :=
  Ensemble.ofPure ρ.spectrum (UnitState.ofBasis ρ.eigenbasis)

/-- The weight of a spectral label is its eigenvalue. -/
lemma weight_spectralEnsemble (ρ : Density H) (i : Fin (Module.finrank ℂ H.state)) :
    ρ.spectralEnsemble.weight i = ρ.eigenvalue i := by
  simp [spectralEnsemble, spectrum, Ensemble.ofPure, Ensemble.weight, Ensemble.ofWeights]

/-- Every state of the spectral ensemble is the corresponding pure eigenstate. -/
lemma state_spectralEnsemble (ρ : Density H) (i : Fin (Module.finrank ℂ H.state)) :
    ρ.spectralEnsemble.state i = pure (UnitState.ofBasis ρ.eigenbasis i) := rfl

/-- Forgetting the spectral label recovers the original density operator. -/
lemma mix_spectralEnsemble (ρ : Density H) : ρ.spectralEnsemble.mix = ρ := by
  apply Density.ext
  simpa only [Ensemble.op_mix, weight_spectralEnsemble, state_spectralEnsemble,
    op_pure, UnitState.coe_ofBasis] using ρ.op_eq_sum_eigenvalue_smul_outer.symm

end

end Qudit.Density
