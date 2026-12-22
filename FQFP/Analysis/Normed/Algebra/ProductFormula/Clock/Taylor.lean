/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Stage
public import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Taylor bounds along moving clock characteristics

The terminal clock may move with the step. The Taylor remainder bound is applied
only in the duration, with the terminal clock fixed during differentiation.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Filter Asymptotics
open scoped Topology

/-- A bound for the top derivative on the oriented segment controls the Taylor remainder
for either sign of the duration, without requiring completeness of the target space. -/
theorem norm_sub_taylor_zero_le_of_iteratedDeriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (n : ℕ) (h : ℝ) (hf : ContDiff ℝ (n + 1 : ℕ) f) (C : ℝ)
    (hC : ∀ t ∈ Set.uIcc 0 h, ‖iteratedDeriv (n + 1) f t‖ ≤ C) :
    ‖f h - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k f 0‖ ≤
      C * |h| ^ (n + 1) := by
  have hM : 0 ≤ C := (norm_nonneg _).trans (hC 0 Set.left_mem_uIcc)
  have hbound := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le
    (f := f) (x := 0) (y := h) (n := n) (M := C) (fun _ _ => hf.contDiffAt)
    (fun t ht => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      apply hC
      simpa [segment_eq_uIcc, AffineMap.lineMap_apply] using
        lineMap_mem_segment ℝ 0 h (Set.Ioo_subset_Icc_self ht))
  have hfac : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
  simpa [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_smul, Real.norm_eq_abs] using
    hbound.trans (div_le_self (by positivity) hfac)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra


/-- Uniform Taylor expansion of a physical factor when the terminal clock is affine in
the step. The formal powers are evaluated at that same moving clock. -/
theorem sweepStageAction_sub_taylor_isBigO (b : ℚ) (hb : b ≠ 0) (x : A)
    (v : entireClockAlgebra A) (s c : ℝ) (n : ℕ) :
    (fun h : ℝ ↦ sweepStageAction (b, x) h (fun u : ℝ ↦ v.val u) (s + c * h) -
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) •
        ((clockField (clockDerivative A) b (sweepClockPotential x) ^ k) v).val (s + c * h : ℝ))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  let X := clockField (clockDerivative A) b (sweepClockPotential x)
  let W := (X ^ (n + 1)) v
  let F (p : ℝ × ℝ) := sweepStageAction (b, x) p.2 (fun u : ℝ ↦ W.val u) (s + c * p.1)
  have hW : Continuous (fun u : ℝ ↦ W.val u) := W.property.continuous.comp Complex.continuous_ofReal
  have hf : Continuous F := by
    unfold F sweepStageAction
    simp only [hb, ite_false]
    apply Continuous.mul
    · unfold sweepTime
      fun_prop
    · exact hW.comp (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ s + c * p.1 + (b : ℝ) * p.2))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1))).exists_bound_of_continuousOn hf.continuousOn
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with h hh
  let z := s + c * h
  let f (t : ℝ) := sweepStageAction (b, x) t (fun u : ℝ ↦ v.val u) z
  have hdiff : ContDiff ℝ (n + 1 : ℕ) f := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro k _
    rw [show f = _ from rfl, iteratedDeriv_sweepStageAction b hb]
    exact fun t ↦ (hasDerivAt_sweepStageAction b hb x _ z t).differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc 0 h) : ‖iteratedDeriv (n + 1) f t‖ ≤ C := by
    rw [show f = _ from rfl, iteratedDeriv_sweepStageAction b hb]
    have hmem : h ∈ Set.Icc (-1 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
    exact hC (h, t) ⟨hmem, Set.uIcc_subset_Icc (by constructor <;> norm_num) hmem ht⟩
  have hTaylor := norm_sub_taylor_zero_le_of_iteratedDeriv_bound f n h hdiff C hbound
  simpa only [f, z, iteratedDeriv_sweepStageAction_zero b hb, norm_pow, Real.norm_eq_abs]
    using hTaylor

end TrotterError
