/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Disk estimates from the order of vanishing

A bound on the boundary of a disk controls the holomorphic factor left after
dividing out a power of the coordinate. For entire functions it suffices to
check the order of vanishing along the real axis.
-/

public section

namespace TrotterError

open Asymptotics Filter Metric
open scoped Topology

/-- A real-axis order estimate detects a zero of an entire Banach-valued function.
The quotient extends across zero and is entire on the same complex plane. -/
theorem exists_differentiable_factor_of_isBigO_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : Differentiable ℂ f) (n : ℕ)
    (h : (fun t : ℝ ↦ f t) =O[𝓝 0] (fun t : ℝ ↦ t ^ n)) :
    ∃ g : ℂ → E, Differentiable ℂ g ∧ ∀ z, f z = z ^ n • g z := by
  obtain ⟨C, _, hC⟩ := h.exists_pos
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f t‖ ≤ C * t ^ n := by
    filter_upwards [hC.bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    simpa [Real.norm_eq_abs, abs_of_pos (show 0 < t from ht')] using ht
  clear h hC
  induction n generalizing f with
  | zero => exact ⟨f, hf, by simp⟩
  | succ n ih =>
    have hl := (hf.continuous.comp Complex.continuous_ofReal).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := 0)
    have h₀ : f 0 = 0 := by
      have hh := le_of_tendsto_of_tendsto hl.norm
        ((continuous_const.mul (continuous_id.pow (n + 1))).continuousAt.continuousWithinAt) hb
      simpa using hh
    let d := dslope f 0
    have hd : Differentiable ℂ d := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have he (z : ℂ) : z • d z = f z := by simpa [h₀, d] using sub_smul_dslope f 0 z
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖d t‖ ≤ C * t ^ n := by
      filter_upwards [hb, self_mem_nhdsWithin] with t ht ht'
      have ht₀ : 0 < t := ht'
      rw [← he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀,
        pow_succ', mul_left_comm C] at ht
      exact (mul_le_mul_iff_right₀ ht₀).mp ht
    obtain ⟨g, hg, heg⟩ := ih hd hbd
    exact ⟨g, hg, fun z ↦ by rw [← he z, heg, ← mul_smul, pow_succ']⟩

/-- A zero of order at least `n` improves the boundary bound throughout the closed disk. -/
theorem norm_le_of_pow_smul_on_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {R M : ℝ} {n : ℕ} (hR : 0 < R) (hg : DiffContOnCl ℂ g (ball 0 R))
    (hfg : ∀ z ∈ closedBall 0 R, f z = z ^ n • g z)
    (hM : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall 0 R) :
    ‖f z‖ ≤ M / R ^ n * ‖z‖ ^ n := by
  rw [hfg z hz, norm_smul, norm_pow, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← closure_ball _ hR.ne'] at hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg _ hz
  intro w hw
  have hw' := frontier_ball_subset_sphere hw
  have hh := hM w hw'
  rw [hfg w (sphere_subset_closedBall hw'), norm_smul, norm_pow,
    show ‖w‖ = R by simpa [mem_sphere] using hw'] at hh
  exact (le_div_iff₀ (pow_pos hR n)).mpr ((mul_comm ..).trans_le hh)

/-- A real-axis order estimate and a boundary bound give a power bound at every real step
in the closed interval `[0, R]`. -/
theorem norm_le_mul_div_pow_of_isBigO_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {R M x : ℝ} {n : ℕ} (hf : Differentiable ℂ f)
    (h : (fun t : ℝ ↦ f t) =O[𝓝 0] (fun t : ℝ ↦ t ^ n)) (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) (hx : 0 ≤ x) (hxR : x ≤ R) :
    ‖f x‖ ≤ M * (x / R) ^ n := by
  obtain ⟨g, hg, hfg⟩ := exists_differentiable_factor_of_isBigO_real hf n h
  have hz : (x : ℂ) ∈ closedBall 0 R := by simpa [mem_closedBall, Real.norm_of_nonneg hx]
  have hb := norm_le_of_pow_smul_on_closedBall hR hg.diffContOnCl (fun z _ ↦ hfg z)
    (fun z hz ↦ hM z (by simpa [mem_sphere] using hz)) hz
  rw [Complex.norm_real, Real.norm_of_nonneg hx, div_mul_eq_mul_div] at hb
  rwa [div_pow, ← mul_div_assoc]

end TrotterError
