/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/EntanglementCatalysis.lean: the three distributions and the two comparisons.
AxQM/Postulates/API/CatalysisStates.lean: identify marginal spectra from diagonal entries.
AxQM/NC/Ch12/Exercise12_21.lean: apply the majorization criterion with a shared catalyst.
Here the comparisons use finitely many thresholds and the states are bipartite vectors.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.ResourceTheory.PureConversion
public import FQFP.CQM.Qudit.State.Composite.BipartiteTensor
public import FQFP.CQM.Qudit.Measurement.Steering
public import FQFP.CQM.Qudit.Classical.Distribution

/-!
# Entanglement catalysis

The source and target have squared Schmidt coefficients `(2/5, 2/5, 1/10, 1/10)`
and `(1/2, 1/4, 1/4, 0)`. Their spectra violate the majorization bound at threshold
`1/4`. Multiplying both distributions by the independent pair `(3/5, 2/5)` restores it.
The resulting finite LOCC protocol returns the catalyst uncorrelated with the target
on every branch of positive probability.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Convexity

namespace Qudit.Catalysis

/-- Squared Schmidt coefficients of the initial pair. -/
def sourceWeights : StdSimplex ℝ (Fin 4) :=
  .ofWeights ![2/5, 2/5, 1/10, 1/10]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])

/-- Squared Schmidt coefficients of the desired pair. -/
def targetWeights : StdSimplex ℝ (Fin 4) :=
  .ofWeights ![1/2, 1/4, 1/4, 0]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])

/-- Squared Schmidt coefficients of the two-qubit catalyst. -/
def catalystWeights : StdSimplex ℝ (Fin 2) :=
  .ofWeights ![3/5, 2/5]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])

/-- At threshold `1/4` the total excess would have to satisfy `3/10 ≤ 1/4`. -/
theorem not_majorize :
    ¬ Majorize sourceWeights.weights targetWeights.weights := by
  intro h
  have ht := h.tailSum_le (1 / 4)
  norm_num [tailSum, sourceWeights, targetWeights, Fin.sum_univ_four, max_def] at ht

/-- The product spectra obey majorization, checked at each entry of the target spectrum. -/
theorem majorize_product :
    Majorize (sourceWeights.prod catalystWeights).weights
      (targetWeights.prod catalystWeights).weights := by
  refine majorize_iff_tailSum_at_right.mpr ⟨?_, by rw [StdSimplex.total_of_fintype,
    StdSimplex.total_of_fintype]⟩
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [tailSum, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
      sourceWeights, targetWeights, catalystWeights, max_def]

/-- A bipartite vector with amplitudes `√pᵢ` on the basis pairs `|i,i⟩`. -/
def pair {n : ℕ} (p : StdSimplex ℝ (Fin n)) : UnitState (std n ⊗ std n) :=
  Ensemble.purifyOfPureWith p (UnitState.ofBasis (ZBasis n)) (ZBasis n)

/-- Initial four-level pair. -/
def source : UnitState (std 4 ⊗ std 4) := pair sourceWeights

/-- Desired four-level pair. -/
def target : UnitState (std 4 ⊗ std 4) := pair targetWeights

/-- The two-qubit state borrowed and returned by the protocol. -/
def catalyst : UnitState (Qubit ⊗ Qubit) := pair catalystWeights

private lemma marginal_apply {n : ℕ} (p : StdSimplex ℝ (Fin n)) (i : Fin n) :
    (Density.pure (pair p)).partialTraceRight.op (ZBasis n i) =
      (p.weights i : ℂ) • ZBasis n i := by
  rw [pair, Ensemble.partialTraceRight_pure_purifyOfPureWith]
  exact Ensemble.op_mix_ofPure_ofBasis_apply _ _ _

/-- The coefficients of a correlated pair give the entire marginal spectrum, including zeros. -/
theorem eigenvalues_marginal {n : ℕ} (p : StdSimplex ℝ (Fin n)) :
    Finset.univ.val.map (Density.pure (pair p)).partialTraceRight.eigenvalue =
      Finset.univ.val.map p.weights :=
  Density.eigenvalues_eq_of_eigenbasis _ (ZBasis n) p.weights (marginal_apply p)

/-- After tensoring the marginals, the spectrum is the independent product distribution. -/
theorem eigenvalues_tensor_marginal {n m : ℕ} (p : StdSimplex ℝ (Fin n))
    (q : StdSimplex ℝ (Fin m)) :
    Finset.univ.val.map ((Density.pure (pair p)).partialTraceRight.tensor
      (Density.pure (pair q)).partialTraceRight).eigenvalue =
      Finset.univ.val.map (p.prod q).weights := by
  apply Density.eigenvalues_eq_of_eigenbasis _ ((ZBasis n).tensorProduct (ZBasis m))
  rintro ⟨i, j⟩
  rw [Density.op_tensor, OrthonormalBasis.tensorProduct_apply]
  exact Operator.tensor_apply_of_eigenvectors (marginal_apply p i) (marginal_apply q j)

/-- Direct conversion violates the marginal spectral criterion. -/
theorem not_majorize_marginal :
    ¬ (Density.pure source).partialTraceRight.Majorize
      (Density.pure target).partialTraceRight :=
  fun h => not_majorize ((majorize_congr_multiset (eigenvalues_marginal sourceWeights)
    (eigenvalues_marginal targetWeights)).mp h)

/-- The catalyst restores the marginal spectral criterion. -/
theorem majorize_tensor_marginal :
    ((Density.pure source).partialTraceRight.tensor
      (Density.pure catalyst).partialTraceRight).Majorize
      ((Density.pure target).partialTraceRight.tensor (Density.pure catalyst).partialTraceRight) :=
  (majorize_congr_multiset (eigenvalues_tensor_marginal sourceWeights catalystWeights)
    (eigenvalues_tensor_marginal targetWeights catalystWeights)).mpr majorize_product

/-- No finite LOCC protocol converts the source pair into the target deterministically. -/
theorem not_loccConvertible :
    ¬ (Density.pure source).LOCCConvertible (Density.pure target) :=
  fun h => not_majorize_marginal ((Density.loccConvertible_pure_iff_majorize _ _).mp h)

/-- With the two-qubit catalyst the conversion succeeds. On each possible branch
the parties recover the original catalyst in a product state with the target pair. -/
theorem loccConvertible_bipartiteTensor :
    (Density.pure (source.bipartiteTensor catalyst)).LOCCConvertible
      (Density.pure (target.bipartiteTensor catalyst)) := by
  rw [Density.loccConvertible_pure_iff_majorize,
    UnitState.partialTraceRight_pure_bipartiteTensor,
    UnitState.partialTraceRight_pure_bipartiteTensor]
  exact majorize_tensor_marginal

end Qudit.Catalysis
