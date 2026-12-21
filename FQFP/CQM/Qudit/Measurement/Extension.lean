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

public import FQFP.CQM.Qudit.Measurement.Transport

/-!
# Extension of a qudit measurement

Transporting effects by a partial isometry gives a measurement on its range.
An extra outcome detects the orthogonal complement. For an isometry, pulling back
the extended measurement recovers the original effects with a zero extra effect.
-/

@[expose] public noncomputable section

open CategoryTheory DaggerCategory

namespace Qudit.POVM

variable {H K : Qudit} {ι : Type*} [Fintype ι] (M : POVM H ι)

/-- Transport the effects by a partial isometry, reporting `none` off its range. -/
def transport (W : H.state →ₗ[ℂ] K.state) (hW : IsStarProjection (W ∘ₗ W.adjoint)) :
    POVM K (Option ι) where
  op
    | some i => Superoperator.conjugate W (M.op i)
    | none => 1 - W ∘ₗ W.adjoint
  positive
    | some i => (M.positive i).conj_adjoint W
    | none => LinearMap.nonneg_iff_isPositive.mp hW.one_sub_nonneg
  sum_op := by
    rw [Fintype.sum_option]
    change 1 - W ∘ₗ W.adjoint + ∑ i, Superoperator.conjugate W (M.op i) = _
    rw [← map_sum, M.sum_op]
    exact sub_add_cancel _ _

/-- Extend a measurement on the source of an isometry to the entire target. -/
def extend (V : H ⟶ K) [IsIsometry V] : POVM K (Option ι) :=
  M.transport V.hom ((isStarProjection_iff_hom _).mp (End.isStarProjection_dagger_comp V))

variable (V : H ⟶ K) [IsIsometry V]

/-- Every old effect is extended by zero off the image. -/
theorem op_extend_some (i : ι) :
    (M.extend V).op (some i) = V.hom ∘ₗ M.op i ∘ₗ V.hom.adjoint := rfl

/-- The extra effect is the projection onto the orthogonal complement of the image. -/
theorem op_extend_none : (M.extend V).op none = 1 - V.hom ∘ₗ V.hom.adjoint := rfl

/-- Pulling the extended effects back recovers each old effect exactly. -/
theorem op_comap_extend_some (i : ι) :
    ((M.extend V).comap V).op (some i) = M.op i := by
  ext x
  simp only [comap, op_extend_some, LinearMap.comp_apply, hom_adjoint_apply_of_isIsometry]

/-- The extra outcome has zero effect on the original system. -/
theorem op_comap_extend_none : ((M.extend V).comap V).op none = 0 := by
  ext x
  simp only [comap, op_extend_none, LinearMap.comp_apply, LinearMap.sub_apply,
    one_apply_eq_self, hom_adjoint_apply_of_isIsometry, sub_self, map_zero, LinearMap.zero_apply]

/-- The probability of detecting the complement on an arbitrary target state. -/
theorem probability_extend_none (σ : Density K) :
    (M.extend V).probability σ none = 1 - σ.expectation (V.hom ∘ₗ V.hom.adjoint) := by
  rw [probability, op_extend_none, Density.expectation_sub, Density.expectation_one]

/-- Embedding the state and extending the measurement preserves every probability. -/
theorem probability_extend_map_some (ρ : Density H) (i : ι) :
    (M.extend V).probability (ρ.map V) (some i) = M.probability ρ i := by
  rw [← probability_comap, probability, op_comap_extend_some]
  rfl

/-- An embedded state never gives the extra outcome. -/
theorem probability_extend_map_none (ρ : Density H) :
    (M.extend V).probability (ρ.map V) none = 0 := by
  rw [← probability_comap, probability, op_comap_extend_none]
  simp [Density.expectation, Density.expectationComplex, Operator.trace]

end Qudit.POVM
