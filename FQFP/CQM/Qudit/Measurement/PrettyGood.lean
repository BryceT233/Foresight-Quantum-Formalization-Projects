/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.POVM
public import FQFP.CQM.Qudit.State.OperatorNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Regularized square-root measurements

Given a family of tests, add the failure effect `δ • 1` before normalizing by the
inverse square root of the total effect. This gives a POVM even when the original
sum has a kernel. The Hayashi–Nagaoka bound controls the probability of a decoding
error by the missed detection, the competing tests and the regularization cost.
-/

open scoped ComplexOrder

namespace Qudit

variable {H : Qudit} {S T D X : Operator H}

namespace Density

/-- Taking expectations preserves the Loewner order. -/
public lemma expectation_mono (ρ : Density H) (h : S ≤ T) :
    ρ.expectation S ≤ ρ.expectation T :=
  Complex.re_le_re (ρ.positive.trace_mul_le_trace_mul_right h)

/-- Bound a conjugated positive observable by the original observable and the error
from replacing `X` by the identity. -/
public lemma expectation_conjugate_le (ρ : Density H) (hT : 0 ≤ T) (X : Operator H) :
    ρ.expectation (star X * T * X) ≤
      2 * ρ.expectation T + 2 * ρ.expectation (star (X - 1) * T * (X - 1)) := by
  have h := ρ.expectation_nonneg
    (LinearMap.nonneg_iff_isPositive.mp (star_left_conjugate_nonneg hT (X - 1 - 1)))
  simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one, Density.expectation_sub] at h ⊢
  linarith

end Density

namespace POVM

private lemma le_sqrt_of_test (hS : 0 ≤ S) (h₁ : S ≤ 1) (hSD : S ≤ D) :
    S ≤ CFC.sqrt D := by
  have h := Commute.mul_nonneg hS (sub_nonneg.mpr h₁)
    ((Commute.one_right S).sub_right (Commute.refl S))
  rw [mul_sub, mul_one, sub_nonneg, ← pow_two] at h
  simpa only [CFC.sqrt_sq S hS] using CFC.sqrt_le_sqrt _ _ (h.trans hSD)

private lemma normalize (hD : 0 ≤ D) (hX : CFC.sqrt D * X = 1) :
    star X * D = CFC.sqrt D ∧ D * X = CFC.sqrt D := by
  have hl := congrArg star hX
  rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq, star_one] at hl
  have hsq := CFC.sqrt_mul_sqrt_self D hD
  constructor
  · calc
      star X * D = star X * (CFC.sqrt D * CFC.sqrt D) := congrArg _ hsq.symm
      _ = CFC.sqrt D := by rw [← mul_assoc, hl, one_mul]
  · calc
      D * X = CFC.sqrt D * CFC.sqrt D * X := congrArg (· * X) hsq.symm
      _ = CFC.sqrt D := by rw [mul_assoc, hX, mul_one]

private lemma decoder_error_le (ρ : Density H) (hS : 0 ≤ S) (h₁ : S ≤ 1) (hT : 0 ≤ T)
    (htotal : S + T = D) (hX : CFC.sqrt D * X = 1) :
    1 - ρ.expectation (star X * S * X) ≤ 2 * (1 - ρ.expectation S) + 4 * ρ.expectation T := by
  have hSD : S ≤ D := htotal ▸ le_add_of_nonneg_right hT
  have hTD : T ≤ D := htotal ▸ le_add_of_nonneg_left hS
  obtain ⟨hl, hr⟩ := normalize (hS.trans hSD) hX
  have hnorm : star X * D * X = 1 := by rw [hl, hX]
  have hsum : ρ.expectation (star X * S * X) + ρ.expectation (star X * T * X) = 1 := by
    rw [← ρ.expectation_add, ← add_mul, ← mul_add, htotal, hnorm, ρ.expectation_one]
  have hle := ρ.expectation_mono (star_left_conjugate_le_conjugate hTD (X - 1))
  conv_rhs at hle =>
    rw [star_sub, star_one, sub_mul, one_mul, sub_mul, mul_sub, mul_sub, mul_one, mul_one,
      hnorm, hl, hr]
    simp only [Density.expectation_sub, Density.expectation_one]
  have hsum' := ρ.expectation_add S T
  rw [htotal] at hsum'
  linarith only [hsum, hsum', hle, ρ.expectation_conjugate_le hT X,
    ρ.expectation_mono (le_sqrt_of_test hS h₁ hSD)]

variable {ι : Type*} [Fintype ι]

private lemma regularizedTotal_pos (A : ι → Operator H) (hA : ∀ i, 0 ≤ A i)
    {δ : ℝ} (hδ : 0 < δ) : IsStrictlyPositive (δ • (1 : Operator H) + ∑ i, A i) :=
  IsStrictlyPositive.of_le (IsStrictlyPositive.smul hδ isStrictlyPositive_one)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i))

/-- Normalize the effects together with a failure effect `δ • 1`. The construction only
requires positivity, even if the sum of the original effects has a kernel. -/
@[expose] public noncomputable def regularizedPrettyGood (A : ι → Operator H)
    (hA : ∀ i, 0 ≤ A i) {δ : ℝ} (hδ : 0 < δ) : POVM H (Option ι) :=
  let D := δ • (1 : Operator H) + ∑ i, A i
  let X := Ring.inverse (CFC.sqrt D)
  let B (i : Option ι) := i.elim (δ • (1 : Operator H)) A
  { op := fun i => star X * B i * X
    positive := by
      intro i
      have hB : 0 ≤ B i := by
        cases i with
        | none => exact smul_nonneg hδ.le zero_le_one
        | some i => exact hA i
      exact LinearMap.nonneg_iff_isPositive.mp (star_left_conjugate_nonneg hB X)
    sum_op := by
      have hD := regularizedTotal_pos A hA hδ
      have hX : CFC.sqrt D * X = 1 :=
        Ring.mul_inverse_cancel _ (IsStrictlyPositive.sqrt D hD).isUnit
      rw [← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_option]
      change star X * D * X = 1
      rw [(normalize hD.nonneg hX).1, hX] }

/-- Born probability for a decoded label or the failure outcome `none`. -/
public theorem probability_regularizedPrettyGood (A : ι → Operator H) (hA : ∀ i, 0 ≤ A i)
    {δ : ℝ} (hδ : 0 < δ) (ρ : Density H) (i : Option ι) :
    (regularizedPrettyGood A hA hδ).probability ρ i =
      let X := Ring.inverse (CFC.sqrt (δ • (1 : Operator H) + ∑ j, A j))
      ρ.expectation (star X * i.elim (δ • (1 : Operator H)) A * X) := rfl

/-- Hayashi–Nagaoka bound for a regularized decoder. Only the selected test needs
to be bounded by the identity. All other outcomes, including failure, count as errors. -/
public theorem regularizedPrettyGood_error_le [DecidableEq ι] (A : ι → Operator H)
    (hA : ∀ i, 0 ≤ A i) {δ : ℝ} (hδ : 0 < δ) (i : ι) (h₁ : A i ≤ 1) (ρ : Density H) :
    1 - (regularizedPrettyGood A hA hδ).probability ρ (some i) ≤
      2 * (1 - ρ.expectation (A i)) + 4 * (δ + ∑ j ∈ Finset.univ.erase i, ρ.expectation (A j)) := by
  let D := δ • (1 : Operator H) + ∑ j, A j
  let T := δ • (1 : Operator H) + ∑ j ∈ Finset.univ.erase i, A j
  have hT : 0 ≤ T := add_nonneg (smul_nonneg hδ.le zero_le_one) (Finset.sum_nonneg fun j _ => hA j)
  have htotal : A i + T = D := by
    unfold T D
    rw [add_left_comm, Finset.add_sum_erase _ A (Finset.mem_univ i)]
  have hD := regularizedTotal_pos A hA hδ
  have hX := Ring.mul_inverse_cancel _ (IsStrictlyPositive.sqrt D hD).isUnit
  have h := decoder_error_le ρ (hA i) h₁ hT htotal hX
  unfold T at h
  rw [ρ.expectation_add, ρ.expectation_smul, ρ.expectation_one, mul_one, ρ.expectation_sum] at h
  exact h

/-- A single regularized square-root measurement decodes each test on every input state.
The outcome `none` denotes failure. The error includes all outcomes except `some i`. -/
public theorem exists_decoder {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Operator H)
    (hA : ∀ i, 0 ≤ A i) (h₁ : ∀ i, A i ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : POVM H (Option ι), ∀ (i : ι) (ρ : Density H),
      1 - M.probability ρ (some i) ≤ 2 * (1 - ρ.expectation (A i)) +
        4 * (δ + ∑ j ∈ Finset.univ.erase i, ρ.expectation (A j)) :=
  ⟨regularizedPrettyGood A hA hδ, fun i => regularizedPrettyGood_error_le A hA hδ i (h₁ i)⟩

end POVM

end Qudit
