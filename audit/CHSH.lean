/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Measurement.BellCHSH

/-! # Check CHSH correlations, game probabilities and the noisy Bell strategy -/

open CategoryTheory MonoidalCategory Qudit

namespace FQFP.Audit

variable {H K : Qudit} (Q R : Observable H) (S T : Observable K)
  (hq : Q.val * Q.val = 1) (hr : R.val * R.val = 1)
  (hs : S.val * S.val = 1) (ht : T.val * T.val = 1)

include hq hr hs ht in
/-- Nielsen and Chuang (2.233) in the order Q, R, S, T with positive commutator term. -/
theorem chshSquare :
    ((Q.tensor S).val + (R.tensor S).val + (R.tensor T).val - (Q.tensor T).val) ^ 2 =
      4 + Operator.tensor (Q.val * R.val - R.val * Q.val) (S.val * T.val - T.val * S.val) := by
  have he : (Q.tensor S).val + (R.tensor S).val + (R.tensor T).val - (Q.tensor T).val =
      (Observable.chsh R Q S T).val := by
    rw [add_comm (Q.tensor S).val, add_assoc, add_comm (Q.tensor S).val, ← add_assoc]
    rfl
  rw [he, Observable.chsh_sq R Q S T hr hq hs ht, Ring.lie_def, Ring.lie_def,
    ← Operator.tensorBilinear_apply, ← Operator.tensorBilinear_apply,
    ← neg_sub (Q.val * R.val), map_neg, LinearMap.neg_apply, sub_neg_eq_add]

include hq hr hs ht in
/-- Absolute Tsirelson bound and the two independent obstructions to violation. -/
theorem chshBounds (ρ : Density (H ⊗ K)) :
    let m := (Q.tensor S).expectation ρ + (R.tensor S).expectation ρ +
      (R.tensor T).expectation ρ - (Q.tensor T).expectation ρ
    |m| ≤ 2 * Real.sqrt 2 ∧
      (2 < |m| → ρ.IsEntangled ∧ ¬ Commute Q.val R.val ∧ ¬ Commute S.val T.val) := by
  intro m
  have he : m = (Observable.chsh R Q S T).expectation ρ := by
    rw [Observable.expectation_chsh]
    unfold m
    abel
  rw [he]
  refine ⟨Observable.abs_expectation_chsh_le R Q S T hr hq hs ht ρ, fun h => ?_⟩
  have hc := Observable.abs_expectation_chsh_le_of_commute R Q S T hr hq hs ht ρ
  exact ⟨Observable.isEntangled_of_lt_abs_expectation_chsh R Q S T hr hq hs ht h,
    fun hq => h.not_ge (hc (.inl hq.symm)), fun hs => h.not_ge (hc (.inr hs))⟩

/-- Average the eight winning output events of the four question pairs directly. -/
theorem chshGame (ρ : Density (H ⊗ K)) :
    let P := fun (M : POVM H Bool) (N : POVM K Bool) => (M.tensor N).probability ρ
    let a := R.signMeasurement hr
    let b := Q.signMeasurement hq
    let c := S.signMeasurement hs
    let d := T.signMeasurement ht
    let w := (P a c (false, false) + P a c (true, true) +
      P a d (false, false) + P a d (true, true) +
      P b c (false, false) + P b c (true, true) +
      P b d (false, true) + P b d (true, false)) / 4
    w ≤ (2 + Real.sqrt 2) / 4 ∧ (ρ.IsSeparable → w ≤ 3 / 4) := by
  simpa only [POVM.chshWinProbability, POVM.parityProbability, Bool.not_false, Bool.not_true,
    add_assoc] using And.intro (Observable.chshWinProbability_le R Q S T hr hq hs ht ρ)
      (Observable.chshWinProbability_le_of_isSeparable R Q S T hr hq hs ht ρ)

/-- The Bell state reaches both bounds and its score strictly exceeds three quarters. -/
theorem optimalBellStrategy :
    Qubit.bellCHSH.expectation bellDensity = 2 * Real.sqrt 2 ∧
      Qubit.bellCHSHWinProbability bellDensity = (2 + Real.sqrt 2) / 4 ∧
      3 / 4 < Qubit.bellCHSHWinProbability bellDensity := by
  refine ⟨Qubit.expectation_bellCHSH, Qubit.bellCHSHWinProbability_bellDensity, ?_⟩
  rw [Qubit.bellCHSHWinProbability_bellDensity]
  linarith [Real.one_lt_sqrt_two]

/-- Check the exact boundary including equality using an explicit white-noise mixture. -/
theorem noisyBellStrategy (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let μ := Density.maximallyMixed Qubit (by simp [Qubit])
    let ρ := Density.mix p hp₀ hp₁ (μ.tensor μ) bellDensity
    Qubit.bellCHSH.expectation ρ = (1 - p) * (2 * Real.sqrt 2) ∧
      (3 / 4 < Qubit.bellCHSHWinProbability ρ ↔ p < 1 - Real.sqrt 2 / 2) ∧
      (p < 1 - Real.sqrt 2 / 2 → ρ.IsEntangled) := by
  simpa only [QuantumChannel.map_depolarizing_tensor_id, bellDensity_partialTraceLeft] using
    And.intro (Qubit.expectation_bellCHSH_depolarizing p hp₀ hp₁)
      (And.intro (Qubit.bellCHSHWinProbability_depolarizing_gt_iff p hp₀ hp₁)
        (Qubit.isEntangled_bellDensity_depolarizing p hp₀ hp₁))

end FQFP.Audit
