/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/MeasurementTransport.lean: transportPOVM and the extra outcome
for the orthogonal complement, adapted to finite-outcome POVMs.
AxQM/Postulates/API/MeasurementTransportBornProb.lean: preservation of the old
outcomes and vanishing of the extra outcome, here for isometrically embedded states.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.NormalState.Compression

/-!
# Detecting discarded mass with a finite measurement

A measurement on a closed subspace extends to the ambient Hilbert space with
one extra outcome. The total probability of the old outcomes is the retained mass.
Only the conditional law needs a positive retention hypothesis.
-/

@[expose] public noncomputable section

open ContinuousLinearMap TauCeti.OperatorIdealFamily

namespace NormalState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} [Fintype ι]

/-- A measurement is determined by its effects. -/
@[ext]
theorem POVM.ext {M N : POVM H ι} (h : M.effect = N.effect) : M = N := by
  cases M
  cases N
  cases h
  rfl

variable [CompleteSpace H]

/-- Pairing a truncated state with an observable amounts to projecting the observable
on both sides and normalizing by the probability of the projection. -/
theorem retained_mul_expectation_truncate (ρ : NormalState H) (U : Submodule ℂ H)
    [U.HasOrthogonalProjection] (hp : 0 < ρ.retained U) (A : H →L[ℂ] H) :
    ρ.retained U * (ρ.truncate U hp).expectation A =
      ρ.expectation (U.starProjection ∘L A ∘L U.starProjection) := by
  unfold expectation expectationComplex
  rw [← Complex.re_ofReal_mul, ← trace_smul, ← comp_smul, retained_smul_truncate, cut,
    ← comp_assoc, ← comp_assoc, ← trace_comp_comm U.starProjection
      (comp_left_mem_finiteSubmodule (A ∘L U.starProjection) ρ.traceClass_mem), ← comp_assoc]

namespace POVM

section Isometry

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (M : POVM H ι) (V : H →ₗᵢ[ℂ] K)

/-- Extend a measurement by zero on the orthogonal complement of the image of an
isometry, adding the outcome `none` for that complement. -/
def extend : POVM K (Option ι) where
  effect
    | some i => V.toContinuousLinearMap ∘L M.effect i ∘L adjoint V.toContinuousLinearMap
    | none => 1 - V.toContinuousLinearMap ∘L adjoint V.toContinuousLinearMap
  nonneg
    | some i => ((nonneg_iff_isPositive.mp (M.nonneg i)).conj_adjoint _).nonneg
    | none => by
      have h : IsStarProjection (V.toContinuousLinearMap ∘L adjoint V.toContinuousLinearMap) := by
        refine ⟨?_, (isPositive_self_comp_adjoint _).isSelfAdjoint⟩
        rw [IsIdempotentElem, mul_def, comp_assoc, ← comp_assoc (adjoint _),
          V.adjoint_comp_self, one_def, id_comp]
      exact h.one_sub_nonneg
  total := by
    simp only [Fintype.sum_option, ← comp_finsetSum, ← finsetSum_comp, M.total, one_def,
      id_comp, sub_add_cancel]

/-- The extension of an old effect vanishes off the image. -/
theorem effect_extend_some (i : ι) :
    (M.extend V).effect (some i) =
      V.toContinuousLinearMap ∘L M.effect i ∘L adjoint V.toContinuousLinearMap := rfl

/-- The extra effect is the projection onto the orthogonal complement. -/
theorem effect_extend_none :
    (M.extend V).effect none = 1 - V.toContinuousLinearMap ∘L adjoint V.toContinuousLinearMap :=
  rfl

/-- Failure probability on an arbitrary ambient state. -/
theorem probability_extend_none (σ : NormalState K) :
    (M.extend V).probability σ none =
      1 - σ.expectation (V.toContinuousLinearMap ∘L adjoint V.toContinuousLinearMap) := by
  rw [probability, effect_extend_none, expectation_sub, expectation_one]

/-- Isometric extension and embedding preserve all old probabilities. -/
theorem probability_extend_map_some (ρ : NormalState H) (i : ι) :
    (M.extend V).probability (ρ.map V) (some i) = M.probability ρ i := by
  rw [probability, effect_extend_some, expectation_map, ← comp_assoc, ← comp_assoc,
    V.adjoint_comp_self, one_def, id_comp, comp_assoc, V.adjoint_comp_self, one_def, comp_id]
  rfl

/-- The extra outcome is impossible for any embedded state. -/
theorem probability_extend_map_none (ρ : NormalState H) :
    (M.extend V).probability (ρ.map V) none = 0 := by
  rw [probability_extend_none, expectation_map, ← comp_assoc, ← comp_assoc,
    V.adjoint_comp_self, one_def, id_comp, V.adjoint_comp_self, expectation_one, sub_self]

/-- Against any embedded approximation, the extra outcome witnesses a lower bound
on the total variation of the measured distributions. -/
theorem probability_extend_none_le_totalVariation (σ : NormalState K) (ρ : NormalState H) :
    (M.extend V).probability σ none ≤
      (∑ i, |(M.extend V).probability σ i - (M.extend V).probability (ρ.map V) i|) / 2 := by
  let d := fun i => (M.extend V).probability σ i - (M.extend V).probability (ρ.map V) i
  have h : d none + ∑ i, d (some i) = 0 := by
    rw [← Fintype.sum_option d]
    simp only [d, Finset.sum_sub_distrib, sum_probability, sub_self]
  have hle : d none ≤ ∑ i, |d (some i)| := by
    rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => neg_le_abs _
  have he : (M.extend V).probability σ none = d none := by
    simp only [d, probability_extend_map_none, sub_zero]
  rw [he, Fintype.sum_option, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  exact add_le_add (le_abs_self _) hle

end Isometry

variable {U : Submodule ℂ H} [U.HasOrthogonalProjection] [CompleteSpace U]
  (M : POVM U ι) (ρ : NormalState H)

/-- The extra outcome measures exactly the discarded probability, even at zero retention. -/
theorem probability_extend_subtype_none :
    (M.extend U.subtypeₗᵢ).probability ρ none = 1 - ρ.retained U := by
  rw [probability_extend_none, Submodule.subtypeₗᵢ_toContinuousLinearMap,
    Submodule.adjoint_subtypeL]
  rfl

/-- The original outcomes together have probability equal to the retained mass. -/
theorem sum_probability_extend_subtype_some :
    ∑ i, (M.extend U.subtypeₗᵢ).probability ρ (some i) = ρ.retained U := by
  have h := (M.extend U.subtypeₗᵢ).sum_probability ρ
  rw [Fintype.sum_option, probability_extend_subtype_none] at h
  exact (add_left_cancel (h.trans (sub_add_cancel _ _).symm))

/-- When the projection has zero probability, each old label has probability zero. -/
theorem probability_extend_subtype_some_of_retained_eq_zero (h : ρ.retained U = 0) (i : ι) :
    (M.extend U.subtypeₗᵢ).probability ρ (some i) = 0 := by
  refine le_antisymm ?_ ((M.extend _).probability_nonneg _ _)
  rw [← h, ← M.sum_probability_extend_subtype_some ρ]
  exact Finset.single_le_sum (fun j _ => (M.extend _).probability_nonneg ρ (some j))
    (Finset.mem_univ i)

/-- The probability of an old label is its conditional probability times the retention. -/
theorem probability_extend_subtype_some (hp : 0 < ρ.retained U) (i : ι) :
    (M.extend U.subtypeₗᵢ).probability ρ (some i) =
      ρ.retained U * M.probability (ρ.compress U hp) i := by
  rw [← M.probability_extend_map_some U.subtypeₗᵢ, map_compress, probability, probability,
    retained_mul_expectation_truncate]
  congr 1
  ext x
  simp only [effect_extend_some, Submodule.subtypeₗᵢ_toContinuousLinearMap,
    Submodule.adjoint_subtypeL, comp_apply, Submodule.starProjection_apply,
    Submodule.subtypeL_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Conditioning on the original labels gives the law of the subspace state. -/
theorem probability_extend_subtype_some_div_retained (hp : 0 < ρ.retained U) (i : ι) :
    (M.extend U.subtypeₗᵢ).probability ρ (some i) / ρ.retained U =
      M.probability (ρ.compress U hp) i := by
  rw [probability_extend_subtype_some M ρ hp, mul_div_cancel_left₀ _ hp.ne']

end POVM

end NormalState
