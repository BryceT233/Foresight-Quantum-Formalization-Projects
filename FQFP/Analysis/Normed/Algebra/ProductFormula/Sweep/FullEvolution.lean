/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Cell
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.WordBound
public import FQFP.Analysis.ODE.HolomorphicEvolution
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Comparison evolution on the full sweep

The interval endpoints are independent of the complex parameter. The half-line limit
is holomorphic in the squared step, including at the origin. On the real-step locus
it is a norm limit of unitary propagators.
-/

@[expose] public noncomputable section

namespace TrotterError

open Filter MeasureTheory Set NormedSpace
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

/-- Evaluation anywhere on the clock disk is dominated by its disk supremum. -/
theorem norm_le_clockDiskSup {f : ℂ → ℂ} (hf : Continuous f) (s : ℝ) {u : ℂ}
    (hu : ‖u - s‖ ≤ 1 / 8) : ‖f u‖ ≤ clockDiskSup f s := by
  unfold clockDiskSup
  have he : {v | ∃ z : ℂ, ‖z - s‖ ≤ 1 / 8 ∧ v = ‖f z‖} =
      (fun z ↦ ‖f z‖) '' Metric.closedBall (s : ℂ) (1 / 8) := by
    ext v
    simp [Metric.mem_closedBall, dist_eq_norm, eq_comm]
  rw [he]
  exact le_csSup ((isCompact_closedBall _ _).bddAbove_image hf.norm.continuousOn)
    ⟨u, Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hu), rfl⟩

/-- Each physical coefficient is integrable over all positive auxiliary times. -/
theorem integrableOn_sweepCorrection (H : List A) {n : ℕ} (hn : 1 < n) :
    IntegrableOn (fun s : ℝ ↦ (sweepCorrection H n).val s) (Ioi 0) := by
  classical
  let X := H.get
  have hX : List.ofFn X = H := List.ofFn_get _
  rw [← hX]
  simp_rw [← sum_sweepWordCoefficient X n hn]
  apply integrable_finsetSum
  intro w hw
  have hf := (differentiable_sweepWordCoefficient H.length n w).continuous
  apply Integrable.smul_const
  apply (integrableOn_sweepWeight.const_mul
    (sweepCoefficientBase H.length ^ n * (n - w.length).factorial)).mono'
    (hf.comp Complex.continuous_ofReal).aestronglyMeasurable
  filter_upwards with s
  apply (norm_le_clockDiskSup hf s (by simp)).trans
  let S := (sweepPhysicalWords H.length n).filter (fun v ↦ v.length = w.length)
  have hmem : w ∈ S := Finset.mem_filter.mpr ⟨hw, rfl⟩
  apply (Finset.single_le_sum (f := fun v ↦ clockDiskSup (sweepWordCoefficient H.length n v) s)
    (fun v _ ↦ (norm_nonneg _).trans (norm_le_clockDiskSup
      (differentiable_sweepWordCoefficient H.length n v).continuous s (u := (s : ℂ))
      (by simp))) hmem).trans
  exact sum_clockDiskSup_sweepWordCoefficient_le _ _ _ (length_mem_sweepPhysicalWords hw).1
    (by lia) s

/-- The modified generator as a polynomial in the squared step. -/
def sweepSquaredGenerator (H : List A) (q : ℕ) (s : ℝ) (z : ℂ) : A :=
  sweepDensity s • H.sum + ∑ j ∈ Finset.range (q - 1),
    z ^ (j + 1) • (sweepCorrection H (2 * j + 3)).val s

/-- Substitution of the squared auxiliary step recovers the M4 generator. -/
theorem sweepSquaredGenerator_sq (H : List A) (q : ℕ) (s : ℝ) (δ : ℂ) :
    sweepSquaredGenerator H q s (δ ^ 2) = sweepComparisonGenerator H q s δ := by
  simp [sweepSquaredGenerator, sweepComparisonGenerator, ← pow_mul, Nat.mul_add]

attribute [local instance] sweepCellRealAlgebra

/-- Full comparison evolution, parametrized by the squared complex step. -/
def sweepFullEvolution (H : List A) (q : ℕ) (z : ℂ) : A :=
  limUnder atTop (timeOrderedExp (fun s ↦ sweepSquaredGenerator H q s z) 0)

private theorem fullEvolution_spec (H : List A) (q : ℕ) :
    Differentiable ℂ (sweepFullEvolution H q) ∧ ∀ z,
      Tendsto (timeOrderedExp (fun s ↦ sweepSquaredGenerator H q s z) 0)
        atTop (𝓝 (sweepFullEvolution H q z)) := by
  let p : Option (Fin (q - 1)) → ℂ → ℂ
    | none => fun _ ↦ 1
    | some j => fun z ↦ z ^ (j.val + 1)
  let B : Option (Fin (q - 1)) → ℝ → A
    | none => fun s ↦ sweepDensity s • H.sum
    | some j => fun s ↦ (sweepCorrection H (2 * j.val + 3)).val s
  have hp i : Differentiable ℂ (p i) := by cases i <;> dsimp [p] <;> fun_prop
  have hc i : Continuous (B i) := by
    cases i with
    | none => exact (differentiable_sweepDensity.continuous.comp
        Complex.continuous_ofReal).smul continuous_const
    | some j => exact ((sweepCorrection H _).property.continuous.comp Complex.continuous_ofReal)
  have hi i : IntegrableOn (B i) (Ioi 0) := by
    cases i with
    | none =>
      apply Integrable.smul_const
      apply (integrableOn_sweepWeight.const_mul (4 * Real.exp (1 / 4))).mono'
        (differentiable_sweepDensity.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      exact ae_of_all _ fun s ↦ norm_sweepDensity_le s (by simp)
    | some j => exact integrableOn_sweepCorrection H (by lia)
  have he z s : (∑ i, p i z • B i s) = sweepSquaredGenerator H q s z := by
    simp only [Fintype.sum_option, p, B, one_smul, sweepSquaredGenerator, add_right_inj]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ z ^ (j + 1) • (sweepCorrection H (2 * j + 3)).val s) _
  obtain ⟨F, hF, hlim⟩ := exists_differentiable_tendsto_timeOrderedExp p B hp hc hi
  simp_rw [he] at hlim
  change ∀ z, Tendsto (@timeOrderedExp A _ (clockRealAlgebra (A := A))
    (fun s ↦ sweepSquaredGenerator H q s z) 0) atTop (𝓝 (F z)) at hlim
  rw [NormedAlgebra.ext_real (clockRealAlgebra (A := A)) sweepCellRealAlgebra] at hlim
  have heq : sweepFullEvolution H q = F := funext fun z ↦ (hlim z).limUnder_eq
  exact heq.symm ▸ ⟨hF, hlim⟩

/-- The half-line propagator is entire in the squared auxiliary step. -/
theorem differentiable_sweepFullEvolution (H : List A) (q : ℕ) :
    Differentiable ℂ (sweepFullEvolution H q) := (fullEvolution_spec H q).1

/-- Taking the upper endpoint to infinity recovers the same family at every vertex. -/
theorem tendsto_sweepFullEvolution (H : List A) (q : ℕ) (δ : ℂ) :
    Tendsto (timeOrderedExp (fun s : ℝ ↦ sweepComparisonGenerator H q s δ) 0)
      atTop (𝓝 (sweepFullEvolution H q (δ ^ 2))) := by
  rw [← funext (fun s : ℝ ↦ sweepSquaredGenerator_sq H q s δ)]
  exact (fullEvolution_spec H q).2 _

/-- With no step correction the limiting physical time is one. -/
theorem sweepFullEvolution_zero (H : List A) (q : ℕ) :
    sweepFullEvolution H q 0 = exp H.sum := by
  have h := (fullEvolution_spec H q).2 0
  simp only [sweepSquaredGenerator, zero_pow (Nat.succ_ne_zero _), zero_smul,
    Finset.sum_const_zero, add_zero] at h
  have ht : Tendsto (fun s ↦ sweepTime s) atTop (𝓝 1) := by
    have hh := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (1 : ℝ)
      (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop))
    simpa [sweepTime, Function.comp_def, sub_eq_add_neg, add_comm] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hh
  have he := ((Complex.continuous_ofReal.tendsto 1).comp ht).smul_const H.sum
  have he' := (exp_continuous.tendsto _).comp he
  apply tendsto_nhds_unique h
  convert he' using 1
  · funext t
    simpa [Function.comp_def] using timeOrderedExp_sweepClockPotential H.sum 0 t
  · simp

/-- Unitarity at every real auxiliary step, after taking the half-line limit. -/
theorem sweepFullEvolution_mem_unitary [StarRing A] [CStarRing A] [StarModule ℂ A]
    [StarModule ℝ A] (H : List A) (hH : ∀ a ∈ H, star a = -a) (q : ℕ) (δ : ℝ) :
    sweepFullEvolution H q ((δ : ℂ) ^ 2) ∈ unitary A := by
  apply isClosed_unitary.mem_of_tendsto (tendsto_sweepFullEvolution H q δ)
  exact .of_forall fun t ↦ timeOrderedExp_mem_unitary_of_skewAdjoint _
    ((differentiable_sweepComparisonGenerator H q δ).continuous.comp Complex.continuous_ofReal)
    (fun s ↦ star_sweepComparisonGenerator_real H hH q s δ) 0 t

/-- The entire relative family shared by all polygon vertices, normalized on the right. -/
def sweepRelativeEvolution [StarRing A] (H : List A) (q : ℕ) (z : ℂ) : A :=
  sweepFullEvolution H q z * star (exp H.sum)

/-- Holomorphy of the relative comparison family on the entire parameter plane. -/
theorem differentiable_sweepRelativeEvolution [StarRing A] (H : List A) (q : ℕ) :
    Differentiable ℂ (sweepRelativeEvolution H q) :=
  (differentiable_sweepFullEvolution H q).mul_const _

/-- Right normalization by the exact evolution preserves unitarity at every real step. -/
theorem sweepRelativeEvolution_mem_unitary [StarRing A] [CStarRing A] [StarModule ℂ A]
    [StarModule ℝ A] (H : List A) (hH : ∀ a ∈ H, star a = -a) (q : ℕ) (t : ℝ) :
    sweepRelativeEvolution H q ((t : ℂ) ^ 2) ∈ unitary A := by
  have hu := sweepFullEvolution_mem_unitary H hH q 0
  simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), sweepFullEvolution_zero] at hu
  exact (unitary A).mul_mem (sweepFullEvolution_mem_unitary H hH q t) (Unitary.star_mem hu)

/-- The constant term of the relative comparison family is the identity. -/
theorem sweepRelativeEvolution_zero [StarRing A] [CStarRing A] [StarModule ℂ A]
    [StarModule ℝ A] (H : List A) (hH : ∀ a ∈ H, star a = -a) (q : ℕ) :
    sweepRelativeEvolution H q 0 = 1 := by
  have hu := sweepFullEvolution_mem_unitary H hH q 0
  simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), sweepFullEvolution_zero] at hu
  exact (congrArg (· * star (exp H.sum)) (sweepFullEvolution_zero H q)).trans
    (Unitary.mul_star_self_of_mem hu)

end TrotterError
