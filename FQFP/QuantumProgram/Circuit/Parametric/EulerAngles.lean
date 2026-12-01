/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Relations
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Output angles of the one-qubit Euler relation

The two complex coordinates and the three branches below implement Figure 3 (E) of
Clément, Delorme and Perdrix (https://arxiv.org/abs/2311.07476). Only scalar and phase-gate
angles are reduced modulo a full turn. The X rotation uses its original half-angle.
-/

@[expose] public noncomputable section

open Complex
namespace QuantumProgram.Parametric

/-- The complex diagonal coordinate of the X–phase–X product after removing its scalar phase. -/
def eulerZ (a b c : ℝ) : ℂ :=
  (Real.cos (b / 2) * Real.cos ((a + c) / 2) : ℝ) +
    (Real.sin (b / 2) * Real.cos ((a - c) / 2) : ℝ) * I

/-- The off-diagonal coordinate, with the sign convention for left-to-right lists. -/
def eulerZ' (a b c : ℝ) : ℂ :=
  (Real.cos (b / 2) * Real.sin ((a + c) / 2) : ℝ) +
    (-(Real.sin (b / 2) * Real.sin ((a - c) / 2)) : ℝ) * I

/-- The two Euler coordinates lie on the unit sphere even in the singular cases. -/
theorem euler_norm_sq (a b c : ℝ) : ‖eulerZ a b c‖ ^ 2 + ‖eulerZ' a b c‖ ^ 2 = 1 := by
  simp only [eulerZ, eulerZ', Complex.sq_norm, normSq_add_mul_I]
  linear_combination
    (Real.cos (b / 2)) ^ 2 * Real.sin_sq_add_cos_sq ((a + c) / 2) +
    (Real.sin (b / 2)) ^ 2 * Real.sin_sq_add_cos_sq ((a - c) / 2) +
    Real.sin_sq_add_cos_sq (b / 2)

/-- Four angles of a global phase followed by phase, X rotation and phase gates. -/
structure EulerAngles where
  /-- Scalar phase angle β₀. -/
  global : ℝ
  /-- Phase angle β₁ applied before the X rotation. -/
  first : ℝ
  /-- X rotation angle β₂. -/
  middle : ℝ
  /-- Phase angle β₃ applied after the X rotation. -/
  last : ℝ

/-- Representative of a scalar or phase-gate angle in the half-open interval of one turn. -/
def phaseRepresentative (x : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 x

theorem phaseRepresentative_mem (x : ℝ) :
    phaseRepresentative x ∈ Set.Ico 0 (2 * Real.pi) := toIcoMod_mem_Ico' _ _

theorem exp_phaseRepresentative (x : ℝ) :
    exp (phaseRepresentative x * I) = exp (x * I) := by
  unfold phaseRepresentative
  rw [toIcoMod]
  push_cast
  exact exp_mul_I_periodic.sub_zsmul_eq _

/-- Phase parameters encoded by the polar angles of the two complex coordinates. -/
def EulerAngles.ofPolar (t u v d : ℝ) : EulerAngles :=
  ⟨phaseRepresentative (t - u), phaseRepresentative (u + v), d,
    phaseRepresentative (u - v)⟩

/-- Evaluate the diagonal, anti-diagonal and nonsingular branches of the output formula. -/
def EulerAngles.ofCoordinates (t : ℝ) (z w : ℂ) : EulerAngles :=
  if w = 0 then .ofPolar t z.arg z.arg 0
  else if z = 0 then .ofPolar t w.arg w.arg Real.pi
  else .ofPolar t z.arg w.arg (2 * (I + (‖z / w‖ : ℂ)).arg)

/-- Compute the four output angles of Figure 3 (E) from its three real inputs. -/
def eulerAngles (a b c : ℝ) : EulerAngles :=
  .ofCoordinates (b / 2) (eulerZ a b c) (eulerZ' a b c)

/-- Diagonal input: the X rotation and the final phase both vanish. -/
theorem eulerAngles_of_offDiagonal_zero {a b c : ℝ} (hw : eulerZ' a b c = 0) :
    eulerAngles a b c =
      ⟨phaseRepresentative (b / 2 - (eulerZ a b c).arg),
        phaseRepresentative (2 * (eulerZ a b c).arg), 0, 0⟩ := by
  simp [eulerAngles, EulerAngles.ofCoordinates, EulerAngles.ofPolar, hw, two_mul,
    phaseRepresentative]

/-- Anti-diagonal input: the X rotation is a half turn and the final phase vanishes. -/
theorem eulerAngles_of_diagonal_zero {a b c : ℝ} (hz : eulerZ a b c = 0) :
    eulerAngles a b c =
      ⟨phaseRepresentative (b / 2 - (eulerZ' a b c).arg),
        phaseRepresentative (2 * (eulerZ' a b c).arg), Real.pi, 0⟩ := by
  have hw : eulerZ' a b c ≠ 0 := by
    intro h
    simpa [hz, h] using euler_norm_sq a b c
  simp [eulerAngles, EulerAngles.ofCoordinates, EulerAngles.ofPolar, hz, hw, two_mul,
    phaseRepresentative]

private theorem polar_halfAngle {z w : ℂ} (hw : w ≠ 0)
    (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    Real.cos (I + (‖z / w‖ : ℂ)).arg = ‖z‖ ∧
    Real.sin (I + (‖z / w‖ : ℂ)).arg = ‖w‖ := by
  let p := I + (‖z / w‖ : ℂ)
  have hre : p.re = ‖z‖ / ‖w‖ := by simp [p]
  have him : p.im = 1 := by simp [p]
  have hp : p ≠ 0 := fun e => by simp [e] at him
  have hw' := norm_pos_iff.mpr hw
  have hs : ‖p‖ ^ 2 = (1 / ‖w‖) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hre, him]
    field_simp
    nlinarith
  have hn : ‖p‖ = 1 / ‖w‖ := by nlinarith [norm_nonneg p, one_div_pos.mpr hw']
  change Real.cos p.arg = _ ∧ Real.sin p.arg = _
  rw [cos_arg hp, sin_arg, hre, him, hn]
  constructor <;> field_simp

/-- Polar data used by the circuit proof, including the cases where an argument is undefined. -/
theorem EulerAngles.ofCoordinates_spec (t : ℝ) (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    ∃ u v d : ℝ, ofCoordinates t z w = ofPolar t u v d ∧
      Real.cos (d / 2) = ‖z‖ ∧ Real.sin (d / 2) = ‖w‖ ∧
      (‖z‖ : ℂ) * exp (u * I) = z ∧ (‖w‖ : ℂ) * exp (v * I) = w := by
  by_cases hw : w = 0
  · subst w
    have hz : ‖z‖ = 1 := by simp only [norm_zero] at h; nlinarith [norm_nonneg z]
    exact ⟨z.arg, z.arg, 0, by simp [ofCoordinates], by simp [hz], by simp,
      norm_mul_exp_arg_mul_I _, by simp⟩
  by_cases hz : z = 0
  · subst z
    have hn : ‖w‖ = 1 := by simp only [norm_zero] at h; nlinarith [norm_nonneg w]
    exact ⟨w.arg, w.arg, Real.pi, by simp [ofCoordinates, hw], by simp, by simp [hn],
      by simp, norm_mul_exp_arg_mul_I _⟩
  obtain ⟨hc, hs⟩ := polar_halfAngle hw h
  exact ⟨z.arg, w.arg, 2 * (I + (‖z / w‖ : ℂ)).arg, by simp [ofCoordinates, hw, hz],
    by simpa using hc, by simpa using hs, norm_mul_exp_arg_mul_I _, norm_mul_exp_arg_mul_I _⟩

/-- The outer phases lie in one turn and the middle rotation lies in the closed half turn. -/
theorem eulerAngles_range (a b c : ℝ) :
    let p := eulerAngles a b c
    p.global ∈ Set.Ico 0 (2 * Real.pi) ∧ p.first ∈ Set.Ico 0 (2 * Real.pi) ∧
      p.middle ∈ Set.Icc 0 Real.pi ∧ p.last ∈ Set.Ico 0 (2 * Real.pi) := by
  have hm (z w : ℂ) : 2 * (I + (‖z / w‖ : ℂ)).arg ∈ Set.Icc 0 Real.pi := by
    have lo : 0 ≤ (I + (‖z / w‖ : ℂ)).arg := arg_nonneg_iff.mpr (by simp)
    have hi : (I + (‖z / w‖ : ℂ)).arg ≤ Real.pi / 2 :=
      arg_le_pi_div_two_iff.mpr (Or.inl (by
        simp only [add_re, I_re, ofReal_re, zero_add]; positivity))
    exact ⟨by linarith, by linarith⟩
  dsimp only [eulerAngles, EulerAngles.ofCoordinates]
  split <;> try split
  all_goals exact ⟨phaseRepresentative_mem _, phaseRepresentative_mem _,
    by first | exact hm _ _ | exact ⟨le_rfl, Real.pi_pos.le⟩ | exact ⟨Real.pi_pos.le, le_rfl⟩,
    phaseRepresentative_mem _⟩

end QuantumProgram.Parametric
