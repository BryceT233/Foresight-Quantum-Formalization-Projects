/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.CHSHGame
public import FQFP.CQM.Qudit.Teleportation.BellDensity
public import FQFP.CQM.Qudit.Channel.Depolarizing
public import FQFP.CQM.Qudit.State.Pure.Qubit

/-!
# Attaining the CHSH bound with the teleportation resource

Alice measures Z or X. Bob measures along their two bisectors. We evaluate
the score on the Bell pair and after depolarization of Alice's qubit.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Qudit

namespace Observable

variable {H : Qudit} (A B : Observable H)

/-- The normalized sum of two anticommuting sign observables. -/
def bisector : Observable H := (Real.sqrt 2)⁻¹ • (A + B)

/-- Anticommuting involutions give another sign measurement along their bisector. -/
theorem bisector_mul_self (ha : A.val * A.val = 1) (hb : B.val * B.val = 1)
    (hab : A.val * B.val = -(B.val * A.val)) :
    (A.bisector B).val * (A.bisector B).val = 1 := by
  change ((Real.sqrt 2)⁻¹ • (A.val + B.val)) * ((Real.sqrt 2)⁻¹ • (A.val + B.val)) = 1
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, TsirelsonInequality.sqrt_two_inv_mul_self,
    add_mul, mul_add, mul_add, ha, hb, hab, ← add_assoc, add_assoc (1 : Operator H),
    neg_add_cancel, add_zero,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Measuring along the two bisectors cancels the crossed correlations. -/
theorem expectation_chsh_bisectors (ρ : Density (H ⊗ H)) :
    (chsh A B (A.bisector B) (A.bisector (-B))).expectation ρ =
      Real.sqrt 2 * ((A.tensor A).expectation ρ + (B.tensor B).expectation ρ) := by
  have he (X Y Z : Observable H) : (X.tensor (Y.bisector Z)).expectation ρ =
      (Real.sqrt 2)⁻¹ * ((X.tensor Y).expectation ρ + (X.tensor Z).expectation ρ) := by
    change ρ.expectation (Operator.tensor X.val ((Real.sqrt 2)⁻¹ • (Y.val + Z.val))) = _
    rw [← Complex.coe_smul, Operator.tensor_smul_right, Complex.coe_smul,
      Density.expectation_smul, ← Operator.tensorBilinear_apply, map_add, Density.expectation_add]
    rfl
  have hn (X : Observable H) : (X.tensor (-B)).expectation ρ = -(X.tensor B).expectation ρ := by
    change ρ.expectation (Operator.tensorBilinear H H X.val (-B.val)) = _
    rw [map_neg, Density.expectation, Density.expectationComplex, neg_mul, Operator.trace,
      map_neg, Complex.neg_re]
    rfl
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_of_mul_eq_one_right (show Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)]
  simp only [expectation_chsh, he, hn, hs]
  ring

end Observable

namespace Qubit

/-- Pauli Z as a sign observable. -/
def observableZ : Observable Qubit := ⟨pauliZ.asHom.hom, isSelfAdjoint_hom isSelfAdjoint_pauliZ⟩

/-- Pauli X as a sign observable. -/
def observableX : Observable Qubit := ⟨pauliX.asHom.hom, isSelfAdjoint_hom isSelfAdjoint_pauliX⟩

theorem observableZ_mul_self : observableZ.val * observableZ.val = 1 :=
  congrArg (fun U : End Qubit => U.asHom.hom) pauliZ_mul_self

theorem observableX_mul_self : observableX.val * observableX.val = 1 :=
  congrArg (fun U : End Qubit => U.asHom.hom) pauliX_mul_self

theorem observableZ_mul_observableX :
    observableZ.val * observableX.val = -(observableX.val * observableZ.val) :=
  congrArg (fun U : End Qubit => U.asHom.hom) pauliZ_mul_pauliX

/-- The CHSH observable with Z and X on Alice's side and their bisectors on Bob's. -/
def bellCHSH : Observable (Qubit ⊗ Qubit) :=
  Observable.chsh observableZ observableX (observableZ.bisector observableX)
    (observableZ.bisector (-observableX))

private lemma bell_correlation (A : Observable Qubit)
    (h : let v := ∑ i, ZBasis 2 i ⊗ₜ[ℂ] ZBasis 2 i
         Operator.tensor A.val A.val v = v) :
    (A.tensor A).expectation bellDensity = 1 := by
  have he : Operator.tensor A.val A.val * bellDensity.op = bellDensity.op := by
    rw [bellDensity_op, mul_smul_comm, Operator.mul_outer, h]
  change (Operator.tensor A.val A.val * bellDensity.op).trace.re = _
  rw [he, Density.trace_one, Complex.one_re]

/-- The Bell resource attains Tsirelson's upper bound. -/
theorem expectation_bellCHSH : bellCHSH.expectation bellDensity = 2 * Real.sqrt 2 := by
  have hz : (observableZ.tensor observableZ).expectation bellDensity = 1 := by
    apply bell_correlation
    simp [Fin.sum_univ_two, observableZ, pauliZ_basis, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
  have hx : (observableX.tensor observableX).expectation bellDensity = 1 := by
    apply bell_correlation
    simp [Fin.sum_univ_two, observableX, pauliX_basis, add_comm]
  rw [bellCHSH, Observable.expectation_chsh_bisectors, hz, hx]
  ring

/-- One-sided depolarization reduces this Bell correlation by the survival probability. -/
theorem expectation_bellCHSH_depolarizing (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let N := QuantumChannel.depolarizing Qubit (by simp [Qubit]) p hp₀ hp₁
    bellCHSH.expectation ((N.tensor (.id Qubit)).map bellDensity) =
      (1 - p) * (2 * Real.sqrt 2) := by
  let μ := Density.maximallyMixed Qubit (by simp [Qubit])
  have hz : observableZ.expectation μ = 0 := by
    simp [μ, Observable.expectation, Density.expectation, Density.expectationComplex,
      inner_smul_right, Operator.trace, LinearMap.trace_eq_sum_inner _ (ZBasis 2), Fin.sum_univ_two,
      observableZ, pauliZ_basis]
  have hx : observableX.expectation μ = 0 := by
    simp [μ, Observable.expectation, Density.expectation, Density.expectationComplex,
      inner_smul_right, Operator.trace, LinearMap.trace_eq_sum_inner _ (ZBasis 2), observableX,
      pauliX_basis, (ZBasis 2).inner_eq_ite]
  have he : bellCHSH.expectation (μ.tensor bellDensity.partialTraceLeft) = 0 := by
    simp only [bellCHSH, Observable.expectation_chsh_bisectors, Observable.expectation_tensor,
      hz, hx, zero_mul, add_zero, mul_zero]
  dsimp only
  rw [QuantumChannel.map_depolarizing_tensor_id, Observable.expectation, Density.expectation_mix,
    ← Observable.expectation, ← Observable.expectation, he, expectation_bellCHSH,
    mul_zero, zero_add]

/-- The probability of winning with the four fixed Pauli and bisector measurements. -/
def bellCHSHWinProbability (ρ : Density (Qubit ⊗ Qubit)) : ℝ :=
  POVM.chshWinProbability (observableZ.signMeasurement observableZ_mul_self)
    (observableX.signMeasurement observableX_mul_self)
    ((observableZ.bisector observableX).signMeasurement
      (Observable.bisector_mul_self _ _ observableZ_mul_self observableX_mul_self
        observableZ_mul_observableX))
    ((observableZ.bisector (-observableX)).signMeasurement
      (Observable.bisector_mul_self _ _ observableZ_mul_self
        (by change -observableX.val * -observableX.val = 1; rw [neg_mul_neg, observableX_mul_self])
        (by change observableZ.val * -observableX.val = -(-observableX.val * observableZ.val)
            rw [mul_neg, neg_mul, observableZ_mul_observableX]))) ρ

/-- The explicit measurements attain the quantum winning probability. -/
theorem bellCHSHWinProbability_bellDensity :
    bellCHSHWinProbability bellDensity = (2 + Real.sqrt 2) / 4 := by
  rw [bellCHSHWinProbability, Observable.chshWinProbability_eq]
  change 1 / 2 + bellCHSH.expectation bellDensity / 8 = _
  rw [expectation_bellCHSH]
  ring

/-- The exact noise threshold for these settings to beat the separable bound.
Failure to violate it does not imply separability. -/
theorem bellCHSHWinProbability_depolarizing_gt_iff (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let N := QuantumChannel.depolarizing Qubit (by simp [Qubit]) p hp₀ hp₁
    3 / 4 < bellCHSHWinProbability ((N.tensor (.id Qubit)).map bellDensity) ↔
      p < 1 - Real.sqrt 2 / 2 := by
  intro N
  rw [bellCHSHWinProbability, Observable.chshWinProbability_eq]
  change 3 / 4 < 1 / 2 + bellCHSH.expectation ((N.tensor (.id Qubit)).map bellDensity) / 8 ↔ _
  rw [expectation_bellCHSH_depolarizing]
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [← mul_lt_mul_iff_right₀ hs (b := p), mul_sub, ← mul_div_assoc (Real.sqrt 2) (Real.sqrt 2),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith

/-- These particular measurement settings witness entanglement below the threshold. -/
theorem isEntangled_bellDensity_depolarizing (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (h : p < 1 - Real.sqrt 2 / 2) :
    let N := QuantumChannel.depolarizing Qubit (by simp [Qubit]) p hp₀ hp₁
    ((N.tensor (.id Qubit)).map bellDensity).IsEntangled := by
  intro N hsep
  apply ((bellCHSHWinProbability_depolarizing_gt_iff p hp₀ hp₁).mpr h).not_ge
  exact Observable.chshWinProbability_le_of_isSeparable _ _ _ _ _ _ _ _ _ hsep

end Qubit

end Qudit
