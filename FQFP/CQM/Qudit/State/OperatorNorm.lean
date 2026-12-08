/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Operator
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The operator norm on qudit operators

Finite dimensionality identifies the linear endomorphisms of a qudit with its bounded
operators. Transporting the Hilbert operator norm along this equivalence equips the existing
operator algebra with its complete C⋆-norm.
-/

@[expose] public section

namespace Qudit.Operator

noncomputable section

variable (H : Qudit)

/-- The Hilbert-space operator norm on qudit endomorphisms. -/
instance : NormedRing (Operator H) :=
  NormedRing.induced _ _ (Module.End.toContinuousLinearMap H.state)
    (Module.End.toContinuousLinearMap H.state).injective

instance : NormedAlgebra ℂ (Operator H) :=
  NormedAlgebra.induced ℂ _ _ (Module.End.toContinuousLinearMap H.state)

instance : CompleteSpace (Operator H) := FiniteDimensional.completeSpace ℂ _

instance : CStarRing (Operator H) where
  norm_mul_self_le A := CStarRing.norm_mul_self_le (LinearMap.toContinuousLinearMap A)

instance : CStarAlgebra (Operator H) where

/-- The Loewner order on operators is the order of their C⋆-algebra. -/
instance : StarOrderedRing (Operator H) :=
  StarOrderedRing.of_nonneg_iff' (fun h z => add_le_add_right h z) fun A => by
    constructor
    · intro h
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
        (show 0 ≤ LinearMap.toContinuousLinearMap A from h)
      exact ⟨B.toLinearMap, congrArg ContinuousLinearMap.toLinearMap hB⟩
    · rintro ⟨B, rfl⟩
      exact star_mul_self_nonneg (LinearMap.toContinuousLinearMap B)

/-- Viewing a qudit operator as a continuous linear map preserves the operator norm. -/
def continuousLinearMapEquiv : Operator H ≃ₗᵢ[ℂ] (H.state →L[ℂ] H.state) where
  toLinearEquiv := (Module.End.toContinuousLinearMap H.state).toLinearEquiv
  norm_map' _ := rfl

/-- Mathlib's operator norm agrees with the norm on qudit operators. -/
@[simp] theorem norm_toContinuousLinearMap {H : Qudit} (A : Operator H) :
    ‖LinearMap.toContinuousLinearMap A‖ = ‖A‖ := rfl

/-- A unitary operator has norm at most one, including on a zero-dimensional space. -/
theorem norm_unitary_le_one {H : Qudit} (U : unitary (Operator H)) : ‖U.val‖ ≤ 1 := by
  rw [← mul_one U.val, CStarRing.norm_coe_unitary_mul U 1]
  exact ContinuousLinearMap.norm_id_le

/-- Taking the real part of the trace preserves the sum of an operator series. -/
theorem hasSum_re_trace {H : Qudit} {ι : Type*} {f : ι → Operator H} {A : Operator H}
    (h : HasSum f A) : HasSum (fun i => (f i).trace.re) A.trace.re :=
  Complex.reCLM.hasSum ((LinearMap.trace ℂ H.state).toContinuousLinearMap.hasSum h)

/-- The extended nonnegative real trace of a sum is the sum of the traces when each is
nonnegative. -/
theorem ofReal_trace_eq_tsum {H : Qudit} {ι : Type*} {f : ι → Operator H} {A : Operator H}
    (h : HasSum f A) (hn : ∀ i, 0 ≤ (f i).trace.re) :
    ENNReal.ofReal A.trace.re = ∑' i, ENNReal.ofReal (f i).trace.re := by
  have hs := hasSum_re_trace h
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn hs.summable]

/-- Taking the extended nonnegative trace commutes with a convergent sum of positive operators. -/
theorem ofReal_trace_eq_tsum_of_nonneg {H : Qudit} {ι : Type*} {f : ι → Operator H}
    {A : Operator H} (h : HasSum f A) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal A.trace.re = ∑' i, ENNReal.ofReal (f i).trace.re :=
  ofReal_trace_eq_tsum h fun i => (LinearMap.nonneg_iff_isPositive.mp (hf i)).re_trace_nonneg

/-- The operator norm of a positive operator is bounded by its real trace. -/
theorem norm_le_re_trace_of_isPositive {H : Qudit} {A : Operator H} (hA : A.IsPositive) :
    ‖A‖ ≤ A.trace.re := by
  obtain ⟨v, rfl⟩ := exists_sum_outer_of_isPositive A hA
  apply (norm_sum_le _ _).trans
  simp only [trace, map_sum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← trace, trace_outer, inner_self_eq_norm_sq_to_K]
  change ‖InnerProductSpace.rankOne ℂ (v i) (v i)‖ ≤ _
  simp [InnerProductSpace.norm_rankOne, pow_two]

/-- A series of positive operators with summable traces is absolutely summable in operator norm. -/
theorem summable_norm_of_summable_re_trace {H : Qudit} {ι : Type*} {f : ι → Operator H}
    (hf : ∀ i, (f i).IsPositive) (h : Summable fun i => (f i).trace.re) :
    Summable fun i => ‖f i‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => norm_le_re_trace_of_isPositive (hf i)) h

/-- A finite total trace guarantees absolute summability of a family of positive operators. -/
theorem summable_norm_of_tsum_ofReal_trace_ne_top {H : Qudit} {ι : Type*} {f : ι → Operator H}
    (hf : ∀ i, (f i).IsPositive) (h : (∑' i, ENNReal.ofReal (f i).trace.re) ≠ ⊤) :
    Summable fun i => ‖f i‖ := by
  apply summable_norm_of_summable_re_trace hf
  have hn (i : ι) : 0 ≤ (f i).trace.re := (hf i).re_trace_nonneg
  simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal h

end

end Qudit.Operator
