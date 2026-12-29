/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.Discrimination
public import FQFP.CQM.Qudit.Error.Fidelity
import FQFP.CQM.Qudit.Measurement.PrettyGood

/-!
# Fidelity bounds for unambiguous discrimination

The overlap of two purifications splits into contributions from the measurement outcomes.
For an unambiguous measurement only the inconclusive outcome can contribute to the
overlap of two distinct signals. We use root fidelity throughout.
-/

open CategoryTheory MonoidalCategory

public section

namespace Qudit.POVM

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- The classical overlap of the outcome distributions bounds root fidelity from above. -/
theorem fidelity_le_sum_sqrt_probability (M : POVM H ι) (ρ σ : Density H) :
    ρ.fidelity σ ≤ ∑ i, Real.sqrt (M.probability ρ i) * Real.sqrt (M.probability σ i) := by
  obtain ⟨ψ, φ, hψ, hφ, he⟩ := (ρ.isGreatest_purification_overlaps σ).1
  let A (i : ι) := (M.op i).sqrt
  have hs (i : ι) : star (A i) * A i = M.op i := by
    rw [LinearMap.star_eq_adjoint, show (A i).adjoint = A i from Operator.adjoint_sqrt _]
    exact Operator.sqrt_mul_sqrt _ (M.positive i)
  let T (i : ι) := Operator.tensorOneHom H H (A i)
  have hn (i : ι) (u : UnitState (H ⊗ H)) :
      ‖T i u.val‖ = Real.sqrt (M.probability (Density.pure u).partialTraceRight i) := by
    rw [← Real.sqrt_sq (norm_nonneg (T i u.val))]
    dsimp only [T]
    rw [Density.norm_tensorOneHom_sq, hs]
    rfl
  have hsum : ∑ i, inner ℂ (T i ψ.val) (T i φ.val) = inner ℂ ψ.val φ.val := by
    simp only [T, Operator.inner_tensorOneHom, hs]
    rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum, M.sum_op, map_one, one_apply_eq_self]
  rw [← he, ← hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [hn, hψ, hφ] using norm_inner_le_norm (𝕜 := ℂ) (T i ψ.val) (T i φ.val)

namespace IsUnambiguous

variable {M : POVM H (Option ι)} {ρ : ι → Density H} (h : M.IsUnambiguous ρ)
include h

/-- The uniform construction retains at least a `1 / card ι` share of the success
probability of any unambiguous measurement, separately for every label. -/
theorem success_le_card_mul_discrimination (i : ι) :
    M.probability (ρ i) (some i) ≤
      Fintype.card ι * (discrimination ρ).probability (ρ i) (some i) := by
  have : Nonempty ι := ⟨i⟩
  rw [probability_discrimination, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact (ρ i).expectation_mono
    (le_ofSubmodule_orthogonal_of_le_ker (M.op_le_one _) (h.competingSupport_le_ker i))

/-- All probability mass lies on the correct label and the inconclusive outcome. -/
theorem probability_none_add_correct (i : ι) :
    M.probability (ρ i) none + M.probability (ρ i) (some i) = 1 := by
  classical
  have hs := M.sum_probability (ρ i)
  rw [Fintype.sum_option, Finset.sum_eq_single i] at hs
  · exact hs
  · exact fun _ _ hne => h.probability_eq_zero hne.symm
  · simp

/-- The geometric mean of the two inconclusive probabilities dominates root fidelity. -/
theorem fidelity_le_sqrt_inconclusive {i j : ι} (hij : i ≠ j) :
    (ρ i).fidelity (ρ j) ≤
      Real.sqrt (M.probability (ρ i) none) * Real.sqrt (M.probability (ρ j) none) := by
  have hb := M.fidelity_le_sum_sqrt_probability (ρ i) (ρ j)
  rw [Fintype.sum_option, Finset.sum_eq_zero, add_zero] at hb
  · exact hb
  · intro k _
    by_cases hk : i = k
    · subst k
      simp [h.probability_eq_zero hij.symm]
    · simp [h.probability_eq_zero hk]

/-- Squared fidelity lower-bounds the product of the two failure probabilities. -/
theorem fidelity_sq_le_mul_inconclusive {i j : ι} (hij : i ≠ j) :
    (ρ i).fidelity (ρ j) ^ 2 ≤ M.probability (ρ i) none * M.probability (ρ j) none := by
  have hb := pow_le_pow_left₀ (Density.fidelity_nonneg ..) (h.fidelity_le_sqrt_inconclusive hij) 2
  rwa [mul_pow, Real.sq_sqrt (M.probability_nonneg ..),
    Real.sq_sqrt (M.probability_nonneg ..)] at hb

/-- With equal priors on two distinct labels, success is at most one minus root fidelity. -/
theorem average_success_le_one_sub_fidelity {i j : ι} (hij : i ≠ j) :
    (M.probability (ρ i) (some i) + M.probability (ρ j) (some j)) / 2 ≤
      1 - (ρ i).fidelity (ρ j) := by
  have hs := sq_nonneg (Real.sqrt (M.probability (ρ i) none) -
    Real.sqrt (M.probability (ρ j) none))
  rw [sub_sq, Real.sq_sqrt (M.probability_nonneg ..), Real.sq_sqrt (M.probability_nonneg ..)] at hs
  linarith only [hs, h.fidelity_le_sqrt_inconclusive hij,
    h.probability_none_add_correct i, h.probability_none_add_correct j]

end IsUnambiguous

end Qudit.POVM
