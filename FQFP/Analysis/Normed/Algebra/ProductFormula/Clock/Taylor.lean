/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Stage
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor bounds along moving clock characteristics

The terminal clock may move with the step. Taylor's integral remainder is applied
only in the duration, with the terminal clock fixed during differentiation.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP Filter Asymptotics
open scoped Topology

/-- A bound for the top derivative on the oriented segment controls the Taylor remainder
for either sign of the duration. -/
theorem norm_sub_taylor_zero_le_of_iteratedDeriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (n : ℕ) (h : ℝ) (hf : ContDiff ℝ (n + 1 : ℕ) f) (C : ℝ)
    (hC : ∀ t ∈ Set.uIcc 0 h, ‖iteratedDeriv (n + 1) f t‖ ≤ C) :
    ‖f h - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) • iteratedDeriv k f 0‖ ≤
      C * |h| ^ (n + 1) := by
  by_cases hh : h = 0
  · subst h
    simp [zero_pow_eq, Finset.sum_ite_eq']
  have hu := uniqueDiffOn_uIcc (Ne.symm hh)
  have he (k : ℕ) (hk : k ≤ n + 1) (t : ℝ) (ht : t ∈ Set.uIcc 0 h) :
      iteratedDerivWithin k f (Set.uIcc 0 h) t = iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (mod_cast hk)) ht
  have ht := taylor_integral_remainder (x₀ := 0) (x := h) (n := n) hf.contDiffOn
  rw [taylor_within_apply] at ht
  simp only [sub_zero] at ht
  have hsum : (∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * h ^ k) •
      iteratedDerivWithin k f (Set.uIcc 0 h) 0) = _ := Finset.sum_congr rfl
        (fun k hk ↦ congrArg (_ • ·) (he k (Finset.mem_range.mp hk).le 0 Set.left_mem_uIcc))
  rw [hsum] at ht
  rw [ht]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |h| ^ n * C) ?_).trans_eq ?_
  · intro t hmem
    have hm := Set.uIoc_subset_uIcc hmem
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial), he _ le_rfl _ hm]
    apply mul_le_mul _ (hC t hm) (norm_nonneg _) (by positivity)
    have hab : |h - t| ≤ |h| := by simpa using Set.abs_sub_right_of_mem_uIcc hm
    exact (div_le_self (by positivity) (by exact_mod_cast n.factorial_pos)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hab _)
  · simp [pow_succ]; ring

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
