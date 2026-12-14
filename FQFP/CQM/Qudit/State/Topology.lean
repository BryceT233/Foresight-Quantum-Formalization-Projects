/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg, Leonardo A. Lessa
-/

/-
Physlib reference for the topology and compactness of density states.
leanprover-community/physlib @ adccea9195c7c347a5f8cde1ddf6874f89ea6a9a
QuantumInfo/States/Mixed/MState.lean

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.TraceDistance
public import FQFP.CQM.Qudit.State.OperatorNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Topology of density operators

Trace distance metrizes the subspace topology from the operator norm. The density operators
form a compact space, including when the state space is zero-dimensional.
-/

@[expose] public section

open scoped ComplexOrder

namespace Qudit.Density

noncomputable section

variable {H : Qudit}

instance : MetricSpace (Density H) where
  dist := traceDistance
  dist_self := traceDistance_self
  dist_comm := traceDistance_comm
  dist_triangle := traceDistance_triangle
  eq_of_dist_eq_zero := fun {ρ σ} => (traceDistance_eq_zero_iff ρ σ).mp

/-- Metric distance between density operators is their trace distance. -/
lemma dist_eq_traceDistance (ρ σ : Density H) : dist ρ σ = ρ.traceDistance σ := rfl

/-- Trace distance controls operator-norm distance with a dimension-independent constant. -/
lemma lipschitzWith_op : LipschitzWith 2 (fun ρ : Density H => ρ.op) := by
  apply LipschitzWith.of_dist_le_mul
  intro ρ σ
  rw [dist_eq_norm_sub, dist_eq_traceDistance, NNReal.coe_ofNat, two_mul_traceDistance]
  exact LinearMap.opNorm_le_traceNorm _

private lemma isEmbedding_op : Topology.IsEmbedding (fun ρ : Density H => ρ.op) := by
  let T : Operator H →L[ℂ] ((H.state →L[ℂ] H.state) →L[ℂ] ℂ) :=
    LinearMap.traceFunctionalLinear.toContinuousLinearMap
  have h : AntilipschitzWith ‖T‖₊ (fun ρ : Density H => ρ.op) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro ρ σ
    rw [dist_eq_norm_sub, dist_eq_traceDistance, traceDistance]
    exact (div_le_self (LinearMap.traceNorm_nonneg _) one_le_two).trans (T.le_opNorm _)
  exact h.isEmbedding lipschitzWith_op.continuous

/-- Density operators embed as a closed subspace of the operator-norm space. -/
theorem isClosedEmbedding_op :
    Topology.IsClosedEmbedding (fun ρ : Density H => ρ.op) := by
  refine ⟨isEmbedding_op, ?_⟩
  have hr : Set.range (fun ρ : Density H => ρ.op) =
      Set.Ici 0 ∩ {A : Operator H | LinearMap.trace ℂ H.state A = 1} := by
    ext A
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨LinearMap.nonneg_iff_isPositive.mpr ρ.positive, ρ.trace_one⟩
    · rintro ⟨hp, ht⟩
      exact ⟨⟨A, LinearMap.nonneg_iff_isPositive.mp hp, ht⟩, rfl⟩
  rw [hr]
  exact isClosed_Ici.inter (isClosed_eq (LinearMap.trace ℂ H.state).continuous_of_finiteDimensional
    continuous_const)

/-- The underlying operator varies continuously in operator norm. -/
@[fun_prop]
lemma continuous_op :
    Continuous (fun ρ : Density H => ρ.op) :=
  isClosedEmbedding_op.continuous

instance : CompactSpace (Density H) := by
  let : ProperSpace (Operator H) := FiniteDimensional.proper ℂ _
  constructor
  have hc := isClosedEmbedding_op.isCompact_preimage (isCompact_closedBall (0 : Operator H) 1)
  convert hc using 1
  symm
  apply Set.eq_univ_of_forall
  intro ρ
  change dist ρ.op 0 ≤ 1
  rw [dist_zero_right, ← ρ.traceNorm_op]
  exact LinearMap.opNorm_le_traceNorm _

/-- The expectation in a fixed state depends continuously on the observable. -/
@[fun_prop]
lemma continuous_expectation (ρ : Density H) :
    Continuous (fun A : Operator H => ρ.expectation A) :=
  Complex.continuous_re.comp <| LinearMap.continuous_of_finiteDimensional
    ((LinearMap.trace ℂ H.state) ∘ₗ LinearMap.mulRight ℂ ρ.op)

/-- An effect's acceptance probability is 1-Lipschitz in the input density operator. -/
lemma lipschitzWith_expectation {A : Operator H} (h₀ : 0 ≤ A) (h₁ : A ≤ 1) :
    LipschitzWith 1 (fun ρ : Density H => ρ.expectation A) := by
  apply LipschitzWith.of_dist_le_mul
  intro ρ σ
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_traceDistance] using
    ρ.abs_expectation_sub_le_traceDistance σ h₀ h₁

end

end Qudit.Density
