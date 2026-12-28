/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Concrete/RelaxationRates.lean and AxQM/NC/Ch8/Exercise8_30.lean:
combinedDampChannel_inner_zero_one and combinedDampChannel_inner_one_one become
toMatrix_phaseDamping_comp_amplitudeDamping on the full operator. transverseRate_eq,
transverseRate_ge_half_longitudinal and transverseRate_gt_half_longitudinal become
transverseRate_eq, half_longitudinalRate_le and half_longitudinalRate_lt with the
logarithms explicit. We also construct the time evolution and prove its composition law.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Channel.AmplitudeDamping
public import FQFP.CQM.Qudit.Channel.PhaseDamping
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Longitudinal and transverse relaxation of a qubit

Nielsen and Chuang, Eq. (7.144) and Exercise 8.30. The longitudinal rate is Γ₁ and
the pure dephasing rate is Γφ. The transverse rate is Γ₂ = Γ₁/2 + Γφ. With rates,
the printed upper bound in the exercise is reversed. For positive rates the reciprocal
times satisfy T₂ ≤ 2 T₁. Complete damping is covered by the channel formulas but has
no finite logarithmic rate.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace Qudit.QuantumChannel

variable {H : Qudit} (b : OrthonormalBasis (Fin 2) ℂ H.state)
    (γ p : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)

/-- Phase damping after energy loss multiplies the two coherence factors.
Only energy loss changes the populations. -/
theorem toMatrix_phaseDamping_comp_amplitudeDamping (A : Operator H) :
    let M := LinearMap.toMatrixOrthonormal b A
    let s : ℂ := Real.sqrt (1 - γ) * Real.sqrt (1 - p)
    LinearMap.toMatrixOrthonormal b (((phaseDamping b p hp₀ hp₁).comp
      (amplitudeDamping b γ h₀ h₁)).toSuperoperator A) =
      !![M 0 0 + γ * M 1 1, s * M 0 1; s * M 1 0, (1 - (γ : ℂ)) * M 1 1] := by
  change LinearMap.toMatrixOrthonormal b ((phaseDamping b p hp₀ hp₁).toSuperoperator
    ((amplitudeDamping b γ h₀ h₁).toSuperoperator A)) = _
  rw [toMatrix_phaseDamping, toMatrix_amplitudeDamping]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [mul_assoc, mul_left_comm]

/-- Energy loss and phase damping commute in the same energy basis. -/
theorem phaseDamping_comp_amplitudeDamping :
    (phaseDamping b p hp₀ hp₁).comp (amplitudeDamping b γ h₀ h₁) =
      (amplitudeDamping b γ h₀ h₁).comp (phaseDamping b p hp₀ hp₁) := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b _ = LinearMap.toMatrixOrthonormal b
    ((amplitudeDamping b γ h₀ h₁).toSuperoperator ((phaseDamping b p hp₀ hp₁).toSuperoperator A))
  rw [toMatrix_phaseDamping_comp_amplitudeDamping, toMatrix_amplitudeDamping,
    toMatrix_phaseDamping]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [mul_assoc]

/-- The negative logarithm of the coherence factor is the sum of half the population
decay rate and the pure dephasing rate, measured per unit time step. -/
theorem transverseRate_eq (hg : γ < 1) (hp : p < 1) :
    -Real.log (Real.sqrt (1 - γ) * Real.sqrt (1 - p)) =
      -Real.log (1 - γ) / 2 + -Real.log (Real.sqrt (1 - p)) := by
  rw [Real.log_mul (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hg))
    (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hp)), Real.log_sqrt (sub_nonneg.mpr hg.le),
    neg_add, neg_div]

include hp₀ in
/-- Additional phase noise can only increase the transverse rate. -/
theorem half_longitudinalRate_le (hg : γ < 1) (hp : p < 1) :
    -Real.log (1 - γ) / 2 ≤ -Real.log (Real.sqrt (1 - γ) * Real.sqrt (1 - p)) := by
  rw [transverseRate_eq γ p hg hp]
  exact le_add_of_nonneg_right (neg_nonneg.mpr (Real.log_nonpos (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (sub_le_self _ hp₀))))

/-- Any positive phase noise strictly violates the upper bound on rates in Exercise 8.30. -/
theorem half_longitudinalRate_lt (hg : γ < 1) (hp : 0 < p) (hp' : p < 1) :
    -Real.log (1 - γ) / 2 < -Real.log (Real.sqrt (1 - γ) * Real.sqrt (1 - p)) := by
  rw [transverseRate_eq γ p hg hp']
  exact lt_add_of_pos_right _ (neg_pos.mpr (Real.log_neg
    (Real.sqrt_pos.mpr (sub_pos.mpr hp'))
    ((Real.sqrt_lt_sqrt (sub_nonneg.mpr hp'.le) (sub_lt_self _ hp)).trans_eq Real.sqrt_one)))

include hp₀ in
/-- For nonzero energy loss the transverse time is at most twice the longitudinal time. -/
theorem transverseTime_le (hg₀ : 0 < γ) (hg : γ < 1) (hp : p < 1) :
    1 / -Real.log (Real.sqrt (1 - γ) * Real.sqrt (1 - p)) ≤ 2 * (1 / -Real.log (1 - γ)) := by
  have h := Real.log_neg (sub_pos.mpr hg) (sub_lt_self _ hg₀)
  refine (one_div_le_one_div_of_le (half_pos (neg_pos.mpr h))
    (half_longitudinalRate_le γ p hp₀ hg hp)).trans_eq ?_
  ring

variable (r d t : ℝ≥0)

/-- Evolution for time `t` at longitudinal rate `r` and pure dephasing rate `d`.
The phase scattering exponent is doubled because coherence uses a square root. -/
def relaxation : QuantumChannel H H :=
  (phaseDamping b (1 - Real.exp (-(2 * (d : ℝ)) * t))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) t.coe_nonneg)))
    (sub_le_self _ (Real.exp_pos _).le)).comp
  (amplitudeDamping b (1 - Real.exp (-(r : ℝ) * t))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr r.coe_nonneg) t.coe_nonneg)))
    (sub_le_self _ (Real.exp_pos _).le))

/-- The two exponential decay laws on all operators, including both off-diagonal entries. -/
theorem toMatrix_relaxation (A : Operator H) :
    let M := LinearMap.toMatrixOrthonormal b A
    let u : ℂ := Real.exp (-(r : ℝ) * t)
    let v : ℂ := Real.exp (-((r : ℝ) / 2 + d) * t)
    LinearMap.toMatrixOrthonormal b ((relaxation b r d t).toSuperoperator A) =
      !![M 0 0 + (1 - u) * M 1 1, v * M 0 1; v * M 1 0, u * M 1 1] := by
  have hs : Real.sqrt (Real.exp (-(r : ℝ) * t)) * Real.sqrt (Real.exp (-(2 * (d : ℝ)) * t)) =
      Real.exp (-((r : ℝ) / 2 + d) * t) := by
    rw [← Real.exp_half, ← Real.exp_half, ← Real.exp_add]
    congr 1
    ring
  unfold relaxation
  rw [toMatrix_phaseDamping_comp_amplitudeDamping]
  simp only [sub_sub_cancel, ← Complex.ofReal_mul, hs, Complex.ofReal_sub, Complex.ofReal_one]

/-- At time zero the evolution is the identity. -/
theorem relaxation_zero : relaxation b r d 0 = id H := by
  simp [relaxation, phaseDamping_zero, amplitudeDamping_zero, id_comp]

/-- Successive intervals add, including when either rate vanishes. -/
theorem relaxation_add (s : ℝ≥0) :
    relaxation b r d (t + s) = (relaxation b r d s).comp (relaxation b r d t) := by
  apply QuantumChannel.ext
  apply LinearMap.ext
  intro A
  apply (LinearMap.toMatrixOrthonormal b).injective
  change LinearMap.toMatrixOrthonormal b _ = LinearMap.toMatrixOrthonormal b
    ((relaxation b r d s).toSuperoperator ((relaxation b r d t).toSuperoperator A))
  rw [toMatrix_relaxation, toMatrix_relaxation, toMatrix_relaxation]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [mul_add, Real.exp_add] <;> ring

include h₀ hp₀ in
/-- At unit time the rates read from a finite damping step reproduce that very channel. -/
theorem relaxation_one_of_probabilities (hg : γ < 1) (hp : p < 1) :
    relaxation b (-Real.log (1 - γ)).toNNReal (-Real.log (Real.sqrt (1 - p))).toNNReal 1 =
      (phaseDamping b p hp₀ hp.le).comp (amplitudeDamping b γ h₀ hg.le) := by
  have hr := neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hg.le) (sub_le_self _ h₀))
  have hd := neg_nonneg.mpr (Real.log_nonpos (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (sub_le_self _ hp₀)))
  have he : -(2 * -Real.log (Real.sqrt (1 - p))) = Real.log (1 - p) := by
    rw [Real.log_sqrt (sub_nonneg.mpr hp.le)]
    ring
  simp only [relaxation, NNReal.coe_one, mul_one, Real.coe_toNNReal _ hr,
    Real.coe_toNNReal _ hd, he, neg_neg, Real.exp_log (sub_pos.mpr hg),
    Real.exp_log (sub_pos.mpr hp), sub_sub_cancel]

end Qudit.QuantumChannel
