/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Sampling a branch once and retaining its record

The sample space is a dependent sum, so each branch may have a different set of
observations. Several statistics may use the same record without being independent.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PMF

variable {B : Type*} {Ω : B → Type*} [∀ b, MeasurableSpace (Ω b)]
  (p : PMF B) (μ : ∀ b, Measure (Ω b))

/-- Draw a label from `p`, then draw the entire record from the corresponding law. -/
def branchMeasure : Measure (Σ b, Ω b) :=
  Measure.sum fun b => p b • (μ b).map (Sigma.mk b)

theorem branchMeasure_apply {s : Set (Σ b, Ω b)} (hs : MeasurableSet s) :
    p.branchMeasure μ s = ∑' b, p b * μ b (Sigma.mk b ⁻¹' s) := by
  rw [branchMeasure, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul, Measure.map_apply (TauCeti.measurable_sigmaMk _) hs]

instance [∀ b, IsProbabilityMeasure (μ b)] : IsProbabilityMeasure (p.branchMeasure μ) where
  measure_univ := by simp [branchMeasure_apply p μ MeasurableSet.univ, p.tsum_coe]

/-- Joint success on shared observations from per-target conditional failure budgets.
Only the branch probabilities weight the budgets. -/
theorem le_branchMeasure_forall [∀ b, IsProbabilityMeasure (μ b)]
    {J : Type*} [Fintype J] (good : J → (Σ b, Ω b) → Prop)
    (hm : ∀ j b, MeasurableSet {x | good j ⟨b, x⟩})
    (δ : B → J → ℝ≥0∞)
    (hδ : ∀ b j, μ b {x | ¬ good j ⟨b, x⟩} ≤ δ b j) :
    1 - (∑' b, p b * ∑ j, δ b j) ≤ p.branchMeasure μ {r | ∀ j, good j r} := by
  let bad : Set (Σ b, Ω b) := ⋃ j, {r | ¬ good j r}
  have hm' : MeasurableSet bad :=
    MeasurableSet.iUnion fun j => TauCeti.measurableSet_sigma_iff.mpr fun b => (hm j b).compl
  have he : {r | ∀ j, good j r} = badᶜ := by ext; simp [bad]
  rw [he, prob_compl_eq_one_sub hm', branchMeasure_apply p μ hm']
  apply tsub_le_tsub_left
  refine tsum_le_tsum fun b => mul_le_mul_right ?_ _
  rw [show Sigma.mk b ⁻¹' bad = ⋃ j, {x | ¬ good j ⟨b, x⟩} from Set.preimage_iUnion]
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => hδ b j)

/-- Joint Chebyshev bound for estimates computed on one shared record. The distance
from each conditional mean to its target consumes part of that target's tolerance.
The remaining positive margin may vary across branches and targets. -/
theorem le_branchMeasure_abs_sub [∀ b, IsProbabilityMeasure (μ b)]
    {J : Type*} [Fintype J] (estimate : J → (Σ b, Ω b) → ℝ) (target ε : J → ℝ)
    (margin : B → J → ℝ) (hpos : ∀ b j, 0 < margin b j)
    (hm : ∀ b j, Measurable fun x => estimate j ⟨b, x⟩)
    (h₂ : ∀ b j, MemLp (fun x => estimate j ⟨b, x⟩) 2 (μ b))
    (hbias : ∀ b j, |(∫ x, estimate j ⟨b, x⟩ ∂μ b) - target j| + margin b j ≤ ε j) :
    1 - (∑' b, p b * ∑ j, ENNReal.ofReal
      (variance (fun x => estimate j ⟨b, x⟩) (μ b) / margin b j ^ 2)) ≤
      p.branchMeasure μ {r | ∀ j, |estimate j r - target j| ≤ ε j} := by
  refine p.le_branchMeasure_forall μ (fun j r => |estimate j r - target j| ≤ ε j)
    (fun j b => measurableSet_le
      (continuous_abs.measurable.comp ((hm b j).sub_const (target j))) measurable_const) _ ?_
  intro b j
  refine le_trans (measure_mono ?_) (meas_ge_le_variance_div_sq (h₂ b j) (hpos b j))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  apply le_of_not_gt
  intro h
  apply hx
  refine (abs_sub_le (estimate j ⟨b, x⟩) (∫ y, estimate j ⟨b, y⟩ ∂μ b) (target j)).trans ?_
  rw [add_comm]
  exact (add_le_add le_rfl h.le).trans (hbias b j)

end PMF
