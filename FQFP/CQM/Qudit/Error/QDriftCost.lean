/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/RandomUnitaryChannel.lean: keeping each unitary with its branch probability.
Here the branches form a classical random variable on sampled qDRIFT paths.
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.CQM.Qudit.Classical.RandomVariable
public import FQFP.CQM.Qudit.Error.QDrift

/-!
# Precision and step counts for qDRIFT

The step count is the natural ceiling of the quadratic error numerator divided by the tolerance.
At zero time or zero total strength, the unique empty path has probability one.
-/

@[expose] public section

namespace Qudit

noncomputable section

open CategoryTheory MonoidalCategory QuantumChannel

/-- Number of independent draws for total strength `Λ`, signed time `t` and tolerance `ε`. -/
def qDriftSteps (Λ t ε : ℝ) : ℕ := ⌈2 * (Λ * t) ^ 2 / ε⌉₊

/-- Vanishing total strength or time selects the empty path. -/
lemma qDriftSteps_eq_zero {Λ t : ℝ} (ha : Λ * t = 0) (ε : ℝ) : qDriftSteps Λ t ε = 0 := by
  simp [qDriftSteps, ha]

/-- A nonzero evolution scale and positive tolerance give a positive step count. -/
lemma qDriftSteps_pos {Λ t ε : ℝ} (ha : Λ * t ≠ 0) (hε : 0 < ε) :
    0 < qDriftSteps Λ t ε :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ha)) hε)

/-- The rounded count is at least the continuous quadratic budget. -/
lemma le_qDriftSteps (Λ t ε : ℝ) : 2 * (Λ * t) ^ 2 / ε ≤ (qDriftSteps Λ t ε : ℝ) :=
  Nat.le_ceil _

/-- Doubling the tolerance halves the integer draw count, rounding up for odd counts. -/
lemma qDriftSteps_two_mul (Λ t ε : ℝ) :
    qDriftSteps Λ t (2 * ε) = (qDriftSteps Λ t ε + 1) / 2 := by
  refine eq_of_forall_ge_iff fun n => ?_
  rw [qDriftSteps, Nat.ceil_le, div_mul_eq_div_div_swap, div_le_iff₀ zero_lt_two,
    ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← Nat.ceil_le]
  unfold qDriftSteps
  lia

/-- The chosen positive count meets the quadratic error budget. -/
lemma qDriftSteps_error_le {Λ t ε : ℝ} (ha : Λ * t ≠ 0) (hε : 0 < ε) :
    2 * (Λ * t) ^ 2 / qDriftSteps Λ t ε ≤ ε := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (qDriftSteps_pos ha hε))).mpr
  rw [mul_comm ε]
  exact (div_le_iff₀ hε).mp (le_qDriftSteps Λ t ε)

/-- The additive rounding cost is at most one gate. -/
lemma qDriftSteps_le {Λ t ε : ℝ} (hε : 0 < ε) :
    (qDriftSteps Λ t ε : ℝ) ≤ 2 * (Λ * t) ^ 2 / ε + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- A positive evolution whose quadratic numerator fits the tolerance uses exactly one gate. -/
lemma qDriftSteps_eq_one {Λ t ε : ℝ} (ha : Λ * t ≠ 0) (hε : 0 < ε)
    (hloose : 2 * (Λ * t) ^ 2 ≤ ε) : qDriftSteps Λ t ε = 1 := by
  apply le_antisymm (Nat.ceil_le.mpr ?_) (qDriftSteps_pos ha hε)
  simpa only [Nat.cast_one] using (div_le_one hε).mpr hloose

/-- Explicit constant for the quadratic cost rate above unit scale. -/
lemma qDriftSteps_le_rate {Λ t ε : ℝ} (hε : 0 < ε) (hx : 1 ≤ (Λ * t) ^ 2 / ε) :
    (qDriftSteps Λ t ε : ℝ) ≤ 3 * ((Λ * t) ^ 2 / ε) := by
  refine (qDriftSteps_le hε).trans ?_
  rw [mul_div_assoc]
  linarith only [hx]

variable {H : Qudit} {ι : Type*} [Fintype ι]

/-- With bounded individual strengths the count grows at most quadratically in the term count. -/
lemma qDriftSteps_le_card_sq_rate (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) {Λ t ε : ℝ}
    (hΛ : ∀ i, h i ≤ Λ) (hε : 0 < ε) (hx : 1 ≤ ((∑ i, h i) * t) ^ 2 / ε) :
    (qDriftSteps (∑ i, h i) t ε : ℝ) ≤
      3 * ((Fintype.card ι : ℝ) ^ 2 * (Λ * t) ^ 2 / ε) := by
  have hs : ∑ i, h i ≤ Fintype.card ι * Λ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hΛ i)
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hh i) hs 2
  refine (qDriftSteps_le_rate hε hx).trans ?_
  rw [mul_pow] at hsq
  rw [mul_pow (∑ i, h i), mul_pow Λ, ← mul_assoc]
  gcongr

/-- A square-root bound on total strength gives linear dependence on the term count. -/
lemma qDriftSteps_le_card_rate (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) {Λ t ε : ℝ}
    (hs : ∑ i, h i ≤ Real.sqrt (Fintype.card ι) * Λ)
    (hε : 0 < ε) (hx : 1 ≤ ((∑ i, h i) * t) ^ 2 / ε) :
    (qDriftSteps (∑ i, h i) t ε : ℝ) ≤ 3 * ((Fintype.card ι : ℝ) * (Λ * t) ^ 2 / ε) := by
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hh i) hs 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  refine (qDriftSteps_le_rate hε hx).trans ?_
  rw [mul_pow (∑ i, h i), mul_pow Λ, ← mul_assoc]
  gcongr

/-- Probability of the ordered independent sample path, including the empty product. -/
def qDriftPathWeight (h : ι → ℝ) {n : ℕ} (ω : Fin n → ι) : ℝ :=
  ∏ k, h (ω k) / ∑ j, h j

/-- Unitary for total time `t` and an ordered path, with the last gate acting on the left. -/
def qDriftPathUnitary (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (t : ℝ)
    {n : ℕ} (ω : Fin n → ι) : unitary (Operator H) :=
  unitaryPath (fun i => hamiltonianRotation (K i) ((∑ j, h j) * (t / n))) ω

variable (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)

/-- The paths of the precision-selected length form a normalized distribution. -/
lemma sum_qDriftPathWeight (t ε : ℝ) :
    ∑ ω : Fin (qDriftSteps (∑ i, h i) t ε) → ι, qDriftPathWeight h ω = 1 := by
  unfold qDriftPathWeight
  rw [← Fintype.sum_pow (fun i => h i / ∑ j, h j), ← Finset.sum_div]
  by_cases hz : ∑ i, h i = 0
  · rw [qDriftSteps_eq_zero (Λ := ∑ i, h i) (t := t) (by rw [hz, zero_mul]) ε, pow_zero]
  · rw [div_self hz, one_pow]

include hh in
/-- Nonnegative term strengths give nonnegative path probabilities. -/
lemma qDriftPathWeight_nonneg {n : ℕ} (ω : Fin n → ι) : 0 ≤ qDriftPathWeight h ω :=
  Finset.prod_nonneg fun k _ => div_nonneg (hh (ω k)) (Finset.sum_nonneg fun i _ => hh i)

/-- The sampled unitary, indexed by the draws at the precision-selected path length. -/
def qDriftPathEnsemble (t ε : ℝ) :
    ClassicalRandomVariable (Fin (qDriftSteps (∑ i, h i) t ε) → ι) (unitary (Operator H)) where
  distribution := .ofWeights (qDriftPathWeight h) (qDriftPathWeight_nonneg h hh)
    (sum_qDriftPathWeight h t ε)
  value := qDriftPathUnitary K h t

/-- The compiler's channel after the independent sample labels are forgotten. -/
def qDriftAverage (t ε : ℝ) : QuantumChannel H H :=
  let paths := qDriftPathEnsemble K h hh t ε
  randomUnitaryOfDistribution paths.distribution paths.value

/-- The full compiled channel is the mixture over the product-weighted path unitaries. -/
lemma toSuperoperator_qDriftAverage (t ε : ℝ) :
    (qDriftAverage K h hh t ε).toSuperoperator =
      ∑ ω : Fin (qDriftSteps (∑ i, h i) t ε) → ι, (qDriftPathWeight h ω : ℂ) •
        (ofUnitary (qDriftPathUnitary K h t ω)).toSuperoperator :=
  toSuperoperator_randomUnitaryOfDistribution (qDriftPathEnsemble K h hh t ε).distribution _

/-- For positive strength the path ensemble is exactly the composition of M1's single steps. -/
theorem toSuperoperator_qDriftAverage_eq_pow (t ε : ℝ) (hpos : 0 < ∑ i, h i) :
    let n := qDriftSteps (∑ i, h i) t ε
    (qDriftAverage K h hh t ε).toSuperoperator =
      (qDriftStep K h hh hpos (t / n)).toSuperoperator ^ n := by
  dsimp only
  rw [toSuperoperator_qDriftStep_pow, toSuperoperator_qDriftAverage]
  rfl

/-- A zero-length sample path implements the identity channel even for an empty label type. -/
theorem qDriftAverage_eq_id_of_steps_zero (t ε : ℝ) (hn : qDriftSteps (∑ i, h i) t ε = 0) :
    qDriftAverage K h hh t ε = QuantumChannel.id H := by
  apply QuantumChannel.ext
  rw [toSuperoperator_qDriftAverage, hn]
  simp only [qDriftPathWeight, Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one,
    one_smul, Finset.univ_unique, Finset.sum_singleton]
  exact Superoperator.conjugate_id H

/-- The compiled qDRIFT error on an arbitrary operator with any finite reference system. -/
theorem traceNorm_amplify_qDriftAverage_sub_le (hK : ∀ i, ‖(K i).val‖ ≤ 1) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) (R : Qudit) (X : Operator (H ⊗ R)) :
    LinearMap.traceNorm (((qDriftAverage K h hh t ε).toSuperoperator -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).amplify R X) ≤
        2 * ε * LinearMap.traceNorm X := by
  by_cases ha : (∑ i, h i) * t = 0
  · have hn := qDriftSteps_eq_zero ha ε
    have hU : hamiltonianRotation (∑ i, h i • K i) t = 1 := by
      rcases mul_eq_zero.mp ha with hz | rfl
      · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hh i).mp hz
        have htotal : ∑ i, h i • K i = 0 := Finset.sum_eq_zero fun i _ => by
          rw [hall i (Finset.mem_univ _)]
          exact Subtype.ext (zero_smul ℝ (K i).val)
        rw [htotal]
        apply Subtype.ext
        simp [hamiltonianRotation_val, hamiltonianGenerator]
      · apply Subtype.ext
        simp [hamiltonianRotation_val]
    have hid : ofUnitary (1 : unitary (Operator H)) = QuantumChannel.id H :=
      QuantumChannel.ext (Superoperator.conjugate_id H)
    rw [qDriftAverage_eq_id_of_steps_zero K h hh t ε hn, hU, hid,
      Superoperator.amplify_sub_apply, sub_self, LinearMap.traceNorm_zero]
    exact mul_nonneg (by positivity) (LinearMap.traceNorm_nonneg X)
  · have hp := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hh i) (left_ne_zero_of_mul ha).symm
    rw [Superoperator.amplify_sub_apply, toSuperoperator_qDriftAverage_eq_pow K h hh t ε hp]
    refine (traceNorm_amplify_qDriftStep_pow_sub_le K h hh hp hK t
      (qDriftSteps_pos ha hε) R X).trans ?_
    apply mul_le_mul_of_nonneg_right _ (LinearMap.traceNorm_nonneg X)
    calc
      _ = 2 * (2 * ((∑ i, h i) * t) ^ 2 / (qDriftSteps (∑ i, h i) t ε : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (qDriftSteps_error_le ha hε) (by norm_num)

/-- Precision of the compiled channel for every nonnegative strength family and real time. -/
theorem half_diamondNorm_qDriftAverage_sub_le (hK : ∀ i, ‖(K i).val‖ ≤ 1) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ((qDriftAverage K h hh t ε).toSuperoperator -
      (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).diamondNorm / 2 ≤
        ε := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm ε 2]
  exact Superoperator.diamondNorm_le _ fun X hX =>
    (traceNorm_amplify_qDriftAverage_sub_le K h hh hK t hε H X).trans
      (mul_le_of_le_one_right (by positivity) hX)

/-- The qDRIFT tolerance bounds output trace distance even with an entangled reference. -/
theorem traceDistance_qDriftAverage_tensor_id_map_le (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (R : Qudit) (ρ : Density (H ⊗ R)) :
    (((qDriftAverage K h hh t ε).tensor (QuantumChannel.id R)).map ρ).traceDistance
      (((ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).tensor
        (QuantumChannel.id R)).map ρ) ≤ ε := by
  have htrace := traceNorm_amplify_qDriftAverage_sub_le K h hh hK t hε R ρ.op
  rw [Superoperator.amplify_sub_apply, ρ.traceNorm_op, mul_one, mul_comm 2 ε] at htrace
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr htrace

end

end Qudit
