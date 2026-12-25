/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/

/-
the-matter-lab/fqchem @ a4e0da36f74e29b52dd3681a57dc1938bb3d0b36
FQChem/StatePrep/ImaginaryTimeProjection/FerromagneticRandomBits.lean
trajectoryError motivates half_diamond_pow_le and precision. We propagate
the decoder error through random unitary channels in diamond norm.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
-/
module

public import FQFP.Geometry.Convex.FiniteBits
public import FQFP.QuantumProgram.Circuit.QDrift
public import FQFP.CQM.Qudit.Classical.Distribution

/-! # Finite-bit qDRIFT with a separate random sampling budget -/

@[expose] public noncomputable section

open Convexity Qudit Qudit.QuantumChannel

namespace Qudit.Superoperator

theorem diamondNorm_sub_triangle {H K : Qudit} (A B C : Superoperator H K) :
    (A - C).diamondNorm ≤ (A - B).diamondNorm + (B - C).diamondNorm := by
  apply diamondNorm_le
  intro X hX
  rw [amplify_sub_apply]
  refine (LinearMap.traceNorm_sub_triangle _ (B.amplify H X) _).trans ?_
  rw [← amplify_sub_apply, ← amplify_sub_apply]
  exact add_le_add (traceNorm_amplify_le_diamondNorm _ X hX)
    (traceNorm_amplify_le_diamondNorm _ X hX)

end Qudit.Superoperator

namespace QuantumProgram.FiniteQDrift

open StdSimplex.FiniteBits

variable {H : Qudit} {ι : Type*} [Fintype ι] (p q : StdSimplex ℝ ι)
  (U : ι → unitary (Operator H))

/-- Changing the mixing law costs at most its total variation per independent step. -/
theorem half_diamond_pow_le (r : ℕ) :
    ((randomUnitaryOfDistribution p U).toSuperoperator ^ r -
      (randomUnitaryOfDistribution q U).toSuperoperator ^ r).diamondNorm / 2 ≤
        r * p.variation q := by
  apply le_trans (div_le_div_of_nonneg_right
    (diamondNorm_pow_sub_pow_le _ _ r) zero_le_two)
  rw [StdSimplex.variation, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ zero_le_two
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [toSuperoperator_randomUnitaryOfDistribution, toSuperoperator_randomUnitaryOfDistribution,
    ← Finset.sum_sub_distrib]
  apply Superoperator.diamondNorm_le
  intro X hX
  rw [← Superoperator.amplifyLinear_apply, map_sum, LinearMap.sum_apply]
  refine (LinearMap.traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul (p.weights i : ℂ) (q.weights i : ℂ) (ofUnitary (U i)).toSuperoperator,
    ← Complex.ofReal_sub, map_smul, Superoperator.amplifyLinear_apply,
    LinearMap.smul_apply, LinearMap.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (((ofUnitary (U i)).traceNorm_amplify_le H X).trans hX)

variable [DecidableEq ι] (b : ℕ) (d : ι)

/-- The random unitary implemented by one uniform b-bit draw. -/
def step : QuantumChannel H H :=
  randomUnitaryOfDistribution (StdSimplex.uniform (Fin (2 ^ b))) (U ∘ draw p b d)

theorem step_eq : step p U b d = randomUnitaryOfDistribution (rounded p b d) U := by
  apply QuantumChannel.ext
  rw [step, toSuperoperator_randomUnitaryOfDistribution,
    toSuperoperator_randomUnitaryOfDistribution]
  simp only [StdSimplex.weights_uniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  exact average_draw p b d (fun i => (ofUnitary (U i)).toSuperoperator)

variable (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)
  (hh : ∀ i, 0 ≤ h i) (hp : 0 < ∑ i, h i)

/-- Strength-proportional ideal label distribution. -/
def strengths (hh : ∀ i, 0 ≤ h i) (hp : 0 < ∑ i, h i) : StdSimplex ℝ ι :=
  .ofWeights (fun i => h i / ∑ j, h j) (fun i => div_nonneg (hh i) hp.le)
    (by rw [← Finset.sum_div, div_self hp.ne'])

/-- Average denotation of circuits driven by r independent b-bit words. -/
def average (hh : ∀ i, 0 ≤ h i) (hp : 0 < ∑ i, h i) (t : ℝ) (r : ℕ) :
    Superoperator H H :=
  (step (strengths h hh hp)
    (fun i => hamiltonianRotation (K i) ((∑ j, h j) * (t / r))) b d).toSuperoperator ^ r

theorem average_programs (t : ℝ) (r : ℕ) :
    average b d K h hh hp t r =
      ∑ ω : Fin r → Fin (2 ^ b), ((∏ _ : Fin r, ((2 : ℝ) ^ b)⁻¹ : ℝ) : ℂ) •
        (UnitaryProgram.sequence
          (qDriftGates K h t (draw (strengths h hh hp) b d ∘ ω))).toChannel.toSuperoperator := by
  rw [average, step, toSuperoperator_randomUnitaryOfDistribution_pow]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [StdSimplex.weights_uniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  exact congrArg Superoperator.conjugate
    (toOperator_sequence_qDriftGates K h t (draw (strengths h hh hp) b d ∘ ω)).symm

/-- Add the finite-bit error to the simulation tolerance, using the original gate count. -/
theorem precision (hK : ∀ i, ‖(K i).val‖ ≤ 1) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := qDriftSteps (∑ i, h i) t ε
    let V := hamiltonianRotation (∑ i, h i • K i) t
    (average b d K h hh hp t r - (ofUnitary V).toSuperoperator).diamondNorm / 2 ≤
      ε + r * (Fintype.card ι / (2 : ℝ) ^ b) := by
  intro r V
  have ha := half_diamondNorm_qDriftAverage_sub_le K h hh hK t hε
  refine le_trans (div_le_div_of_nonneg_right (Superoperator.diamondNorm_sub_triangle _
    (qDriftAverage K h hh t ε).toSuperoperator _) zero_le_two) ?_
  rw [add_div, add_comm]
  refine add_le_add ha ?_
  rw [Superoperator.diamondNorm_sub_comm, toSuperoperator_qDriftAverage_eq_pow K h hh t ε hp,
    average, step_eq]
  exact (half_diamond_pow_le (strengths h hh hp) (rounded (strengths h hh hp) b d)
    (fun i => hamiltonianRotation (K i) ((∑ j, h j) * (t / r))) r).trans
      (mul_le_mul_of_nonneg_left (variation_le _ _ _) (Nat.cast_nonneg _))

end QuantumProgram.FiniteQDrift
