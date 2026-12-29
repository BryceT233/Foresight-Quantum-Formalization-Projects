/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Measurement.CHSH
public import FQFP.CQM.Qudit.Measurement.Joint

/-!
# The CHSH game with local binary measurements

The questions are independent uniform bits. The two output bits must agree
except when both questions are true. We compute the score from joint Born
probabilities and relate it to the Bell observable for sign measurements.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Qudit

variable {H K : Qudit}

namespace POVM

/-- Probability that the XOR of the local outputs equals the requested bit. -/
def parityProbability (M : POVM H Bool) (N : POVM K Bool) (ρ : Density (H ⊗ K)) (b : Bool) : ℝ :=
  (M.tensor N).probability ρ (false, b) + (M.tensor N).probability ρ (true, !b)

/-- Success probability for the four equally likely CHSH questions. -/
def chshWinProbability (M₀ M₁ : POVM H Bool) (N₀ N₁ : POVM K Bool) (ρ : Density (H ⊗ K)) : ℝ :=
  (M₀.parityProbability N₀ ρ false + M₀.parityProbability N₁ ρ false +
    M₁.parityProbability N₀ ρ false + M₁.parityProbability N₁ ρ true) / 4

end POVM

namespace Observable

variable (A : Observable H) (B : Observable K)

/-- The difference of the two sign effects recovers the measured observable. -/
theorem sub_signProjector : A.signProjector false - A.signProjector true = A.val := by
  simp [signProjector, ← two_smul ℂ]

/-- Joint sign correlation equals the probability of agreement minus that of disagreement. -/
theorem expectation_tensor_eq_sub_parityProbability (ha : A.val * A.val = 1)
    (hb : B.val * B.val = 1) (ρ : Density (H ⊗ K)) :
    let M := A.signMeasurement ha
    let N := B.signMeasurement hb
    (A.tensor B).expectation ρ = M.parityProbability N ρ false - M.parityProbability N ρ true := by
  let f := Operator.tensorBilinear H K
  let p (i j : Bool) := ρ.expectation (f (A.signProjector i) (B.signProjector j))
  change ρ.expectation (f A.val B.val) =
    (p false false + p true true) - (p false true + p true false)
  rw [← A.sub_signProjector, ← B.sub_signProjector, f.map_sub₂, map_sub, map_sub]
  simp only [Density.expectation_sub, p]
  abel

/-- Probability of the requested parity in terms of the correlation. -/
theorem parityProbability_signMeasurement (ha : A.val * A.val = 1) (hb : B.val * B.val = 1)
    (ρ : Density (H ⊗ K)) (b : Bool) :
    (A.signMeasurement ha).parityProbability (B.signMeasurement hb) ρ b =
      (1 + (if b then -1 else 1) * (A.tensor B).expectation ρ) / 2 := by
  have hs := ((A.signMeasurement ha).tensor (B.signMeasurement hb)).sum_probability ρ
  rw [Fintype.sum_prod_type] at hs
  rw [expectation_tensor_eq_sub_parityProbability A B ha hb]
  cases b <;> simp only [POVM.parityProbability, Fintype.sum_bool, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true] at hs ⊢ <;> linarith

variable (A₀ A₁ : Observable H) (B₀ B₁ : Observable K)
  (ha : A₀.val * A₀.val = 1) (ha' : A₁.val * A₁.val = 1)
  (hb : B₀.val * B₀.val = 1) (hb' : B₁.val * B₁.val = 1)
  (ρ : Density (H ⊗ K))

local notation "score" => POVM.chshWinProbability (A₀.signMeasurement ha)
  (A₁.signMeasurement ha') (B₀.signMeasurement hb) (B₁.signMeasurement hb') ρ

/-- For sign measurements the winning probability is affine in the CHSH expectation. -/
theorem chshWinProbability_eq :
    score = 1 / 2 + (chsh A₀ A₁ B₀ B₁).expectation ρ / 8 := by
  simp only [POVM.chshWinProbability, parityProbability_signMeasurement, Bool.false_eq_true,
    ite_false, ite_true, expectation_chsh]
  ring

/-- The quantum upper bound for a strategy using local sign measurements. -/
theorem chshWinProbability_le : score ≤ (2 + Real.sqrt 2) / 4 := by
  rw [chshWinProbability_eq]
  linarith only [(le_abs_self _).trans (abs_expectation_chsh_le A₀ A₁ B₀ B₁ ha ha' hb hb' ρ)]

/-- A strategy sharing a separable state wins at most three quarters of the games. -/
theorem chshWinProbability_le_of_isSeparable (hρ : ρ.IsSeparable) : score ≤ 3 / 4 := by
  rw [chshWinProbability_eq]
  have h := abs_expectation_chsh_le_of_isSeparable A₀ A₁ B₀ B₁ ha ha' hb hb' hρ
  linarith only [(le_abs_self _).trans h]

end Observable

end Qudit
