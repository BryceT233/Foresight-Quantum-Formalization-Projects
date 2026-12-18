/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.InnerProductSpace.TraceNorm
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Norming

/-!
# Finite-dimensional trace norms and the nuclear norm

The trace pairing on endomorphisms gives exactly the Schatten 1-norm.
-/

public section

namespace LinearMap

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The trace norm is the supremum over finite-rank contractions. -/
theorem ofReal_traceNorm_eq_iSup (A : E →ₗ[ℂ] E) :
    ENNReal.ofReal (traceNorm A) =
      ⨆ (B : E →L[ℂ] E) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
        ‖trace ℂ E (A.toContinuousLinearMap ∘L B).toLinearMap‖ₑ := by
  have pair (B : E →L[ℂ] E) :
      trace ℂ E (A.toContinuousLinearMap ∘L B).toLinearMap = traceFunctional A B := by
    change trace ℂ E (A * B.toLinearMap) = trace ℂ E (B.toLinearMap * A)
    exact trace_mul_comm _ _ _
  let r := ⨆ (B : E →L[ℂ] E) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
        ‖trace ℂ E (A.toContinuousLinearMap ∘L B).toLinearMap‖ₑ
  have upper : r ≤ ENNReal.ofReal (traceNorm A) := by
    refine iSup_le fun B ↦ iSup_le fun _ ↦ iSup_le fun hB ↦ ?_
    rw [pair, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (((traceFunctional A).le_opNorm B).trans
      (mul_le_of_le_one_right (norm_nonneg _) hB))
  refine le_antisymm ?_ upper
  have hr : r ≠ ∞ := (lt_of_le_of_lt upper ENNReal.ofReal_lt_top).ne
  apply (ENNReal.ofReal_le_iff_le_toReal hr).2
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (f := traceFunctional A)
    ENNReal.toReal_nonneg fun B hB ↦ ?_
  have hfin : ∃ k : ℕ, B.rank ≤ k :=
    ⟨Module.finrank ℂ E, B.toLinearMap.rank_le_range.trans (Module.finrank_eq_rank ℂ E).symm.le⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hr).1
  rw [ofReal_norm, ← pair]
  exact le_iSup_of_le B (le_iSup_of_le hfin (le_iSup_of_le hB.le le_rfl))

/-- The finite-dimensional trace norm agrees with the extended nuclear norm. -/
theorem ofReal_traceNorm_eq_nuclearENorm (A : E →ₗ[ℂ] E) :
    ENNReal.ofReal (traceNorm A) = A.toContinuousLinearMap.nuclearENorm := by
  let := FiniteDimensional.completeSpace ℂ E
  rw [ofReal_traceNorm_eq_iSup, ContinuousLinearMap.nuclearENorm_eq_iSup_trace_comp]
  simp only [ContinuousLinearMap.trace_eq_linearMap_trace]

end LinearMap
