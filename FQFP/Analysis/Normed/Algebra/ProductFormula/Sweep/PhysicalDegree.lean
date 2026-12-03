/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Clock.BracketProjection
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Expansion
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.StageUniqueness
public import FQFP.Algebra.Lie.BCH.StrangCubic
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Physical degree of the modified sweep generator

The triangular probe has an exact Strang step, hence its nonlinear clock
logarithm is zero. Its first two superdiagonals extract the low-degree rows
of the original correction.
-/

@[expose] public noncomputable section

namespace TrotterError

open FQFP ClockBracketTerm NormedSpace Matrix
open scoped Matrix.Norms.Operator

variable {ι A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]
attribute [local instance] clockRealAlgebra

private local instance probeComplete : @CompleteSpace (Matrix (Fin 3) (Fin 3) A)
    (Matrix.linftyOpNormedRing.toSeminormedRing.toPseudoMetricSpace.toUniformSpace) :=
  inferInstanceAs (CompleteSpace (Fin 3 → Fin 3 → A))

private theorem log_lift_zero {m : ℕ} (H : Fin m → A) (n : ℕ) (hn : 1 < n) :
    sweepStageLogCoeff (strangClockStages (-1) (List.ofFn (firstSuperdiagonal ∘ H))) n = 0 := by
  let L := strangClockStages (-1) (List.ofFn (firstSuperdiagonal ∘ H))
  let p : ℚ × Matrix (Fin 3) (Fin 3) A := (-1, firstSuperdiagonal (∑ i, H i))
  have hl (a) (ha : a ∈ L) : a.1 ≠ 0 := by
    have hab := abs_speed_strangClockStages _ _ ha
    intro he
    norm_num [he] at hab
  have hr (a) (ha : a ∈ [p]) : a.1 ≠ 0 := by simp_all [p]
  have he (v : entireClockAlgebra (Matrix (Fin 3) (Fin 3) A)) (s h : ℝ) :
      sweepStageProduct L h (fun u : ℝ ↦ v.val u) s =
        sweepStageProduct [p] h (fun u : ℝ ↦ v.val u) s := by
    have hphys := sweepStageProduct_eq_suzuki2 (firstSuperdiagonal ∘ H) h
      (fun u : ℝ ↦ v.val u) (s - h)
    rw [sub_add_cancel] at hphys
    rw [show sweepStageProduct L h (fun u : ℝ ↦ v.val u) s = _ from hphys]
    simp only [sweepStageProduct, List.foldr_cons, List.foldr_nil, sweepStageAction, p]
    simp only [show (-1 : ℚ) ≠ 0 by decide, ite_false, Rat.cast_neg, Rat.cast_one, neg_one_mul,
      ← sub_eq_add_neg, div_neg, div_one, neg_sub]
    rw [suzuki2_firstSuperdiagonal]
    rfl
  rw [sweepStageLogCoeff_eq_of_action_eq L [p] hl hr he]
  exact expListLogCoeff_singleton_of_ne_one (sweepStageField p) n (by lia)

private theorem sum_lifted_logRows_zero {m : ℕ} (l : List ι) (b : ι → ℚ) (x : ι → A)
    (H : Fin m → A) (hl : l.map (fun i ↦ (b i, x i)) = strangClockStages (-1) (List.ofFn H))
    (n : ℕ) (hn : 1 < n) :
    ((logRows b l n).map (eval (firstSuperdiagonal ∘ x))).sum = 0 := by
  have hs := strangClockStages_map firstSuperdiagonal (-1) (List.ofFn H)
  rw [List.map_ofFn, ← hl, List.map_map] at hs
  have he := congrArg (fun T : Module.End ℚ
    (entireClockAlgebra (Matrix (Fin 3) (Fin 3) A)) ↦ T 1) (log_lift_zero H n hn)
  rw [sweepStageLogCoeff, hs, List.map_map] at he
  rw [sum_eval_logRows _ _ _ _ hn]
  exact he

/-- All nonlinear corrections admit an exact expansion using only physical words of length
at least three. Labels may keep track of the original position and scalar weight of a stage. -/
theorem sum_highDegree_logRows {m : ℕ} (l : List ι) (b : ι → ℚ) (x : ι → A)
    (H : Fin m → A) (hl : l.map (fun i ↦ (b i, x i)) = strangClockStages (-1) (List.ofFn H))
    (n : ℕ) (hn : 1 < n) :
    (((logRows b l n).filter (fun p ↦ 3 ≤ p.word.length)).map (eval x)).sum =
      sweepCorrection (List.ofFn H) n := by
  let rows := logRows b l n
  have hzero : ((rows.filter (fun p ↦ p.word.length ≤ 2)).map (eval x)).sum = 0 := by
    apply Subtype.ext
    funext z
    rw [sum_lowDegree_rows_eq, show (rows.map (eval (firstSuperdiagonal ∘ x))).sum = 0 from
      sum_lifted_logRows_zero l b x H hl n hn]
    exact zero_add _
  have hsplit (v : List (ClockBracketTerm ι)) :
      ((v.filter (fun p ↦ 3 ≤ p.word.length)).map (eval x)).sum +
      ((v.filter (fun p ↦ p.word.length ≤ 2)).map (eval x)).sum = (v.map (eval x)).sum := by
    induction v with
    | nil => simp
    | cons a t ih =>
      by_cases ha : 3 ≤ a.word.length
      · simp [ha, show ¬a.word.length ≤ 2 by lia, ih, add_assoc]
      · simp [ha, show a.word.length ≤ 2 by lia, ← ih]
        abel
  have hh := hsplit rows
  rw [hzero, add_zero] at hh
  have hs := strangClockStages_map (sweepPotentialMap (A := A)) (-1) (List.ofFn H)
  change strangClockStages (-1) ((List.ofFn H).map sweepClockPotential) = _ at hs
  rw [hh, sum_eval_logRows _ _ _ _ hn, sweepCorrection, strangClockCorrection, strangClockFields,
    hs, ← hl, List.map_map, List.map_map]
  rfl

end TrotterError

