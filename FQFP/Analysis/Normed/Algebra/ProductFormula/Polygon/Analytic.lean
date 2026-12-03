/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Polygon.Cancellation
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Analytic polygon cancellation

For an analytic function into a complex Banach algebra with value one at zero,
the squared-sine polygon product is analytic on a smaller disk and differs from
one by at most a constant times `‖z‖ ^ q`. This is the fixed-order estimate in
`prop:analytic-polygon` of Murota, Dai and Koczor,
*Product Formulae with Exponentially Improved Overhead*.
-/

@[expose] public noncomputable section

namespace FQFP

open Asymptotics Filter PowerSeries
open scoped NNReal Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The pointwise ordered polygon product. Near zero, each inverse factor is
the inverse of an algebra unit. -/
def polygonMap (q : ℕ) (F : ℂ → A) (z : ℂ) : A :=
  ((List.range (2 * q - 1)).map fun j ↦
    let a := F ((polygonNode q (j + 1) : ℂ) * z)
    if (j + 1) % 2 = 0 then Ring.inverse a else a).prod

private def asMultilinear (P : PowerSeries A) : FormalMultilinearSeries ℂ ℂ A :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (coeff n P)

private theorem asMultilinear_apply (P : PowerSeries A) (n : ℕ) (z : ℂ) :
    asMultilinear P n (fun _ ↦ z) = z ^ n • coeff n P := by
  simp [asMultilinear, ContinuousMultilinearMap.mkPiRing_apply]

private def RepresentsAtZero (f : ℂ → A) (P : PowerSeries A) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ),
    Summable (fun n ↦ ‖z ^ n • coeff n P‖) ∧ HasSum (fun n ↦ z ^ n • coeff n P) (f z)

private theorem represents_of_hasFPowerSeriesAt {f : ℂ → A}
    {p : FormalMultilinearSeries ℂ ℂ A} (hp : HasFPowerSeriesAt f p 0) :
    RepresentsAtZero f (mk p.coeff) := by
  obtain ⟨r, hr⟩ := hp
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with z hz
  simp only [coeff_mk, ← FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  exact ⟨p.summable_norm_apply (Metric.eball_subset_eball hr.r_le hz),
    by simpa only [zero_add] using hr.hasSum hz⟩

private theorem RepresentsAtZero.hasFPowerSeriesAt {f : ℂ → A} {P : PowerSeries A}
    (h : RepresentsAtZero f P) : HasFPowerSeriesAt f (asMultilinear P) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  let s : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hs : (s : ℝ) < r := by change r / 2 < r; linarith
  have hsr : ((s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg] using hs
  refine ⟨s, ⟨(asMultilinear P).le_radius_of_summable ?_, by exact_mod_cast half_pos hr, ?_⟩⟩
  · simpa only [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg s.coe_nonneg,
      asMultilinear, ContinuousMultilinearMap.norm_mkPiRing, mul_comm] using (hball hsr).1
  · intro z hz
    rw [Metric.eball_coe] at hz
    simpa only [asMultilinear_apply, zero_add] using
      (hball (Metric.ball_subset_ball hs.le hz)).2

private theorem RepresentsAtZero.unique {f : ℂ → A} {P Q : PowerSeries A}
    (hP : RepresentsAtZero f P) (hQ : RepresentsAtZero f Q) : P = Q := by
  have h := hP.hasFPowerSeriesAt.eq_formalMultilinearSeries hQ.hasFPowerSeriesAt
  ext n
  simpa only [asMultilinear_apply, one_pow, one_smul] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ A ↦ p n (fun _ ↦ 1)) h

private theorem RepresentsAtZero.congr {f g : ℂ → A} {P : PowerSeries A}
    (hP : RepresentsAtZero f P) (h : f =ᶠ[𝓝 0] g) : RepresentsAtZero g P := by
  filter_upwards [hP, h] with z hz heq
  simpa only [← heq] using hz

private theorem RepresentsAtZero.one :
    RepresentsAtZero (fun _ ↦ 1 : ℂ → A) 1 := by
  filter_upwards with z
  have h (n : ℕ) (hn : n ≠ 0) : z ^ n • coeff n (1 : PowerSeries A) = 0 := by
    simp [coeff_one, hn]
  refine ⟨(hasSum_single 0 (fun n hn ↦ ?_)).summable, ?_⟩
  · rw [h n hn, norm_zero]
  · simpa using hasSum_single 0 h

private theorem RepresentsAtZero.rescale {f : ℂ → A} {P : PowerSeries A}
    (hP : RepresentsAtZero f P) (c : ℂ) :
    RepresentsAtZero (fun z ↦ f (c * z)) (centralRescale c P) := by
  have hcont : Tendsto (fun z : ℂ ↦ c * z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ ↦ c * z) := by fun_prop
    simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℂ))).tendsto
  filter_upwards [hcont.eventually hP] with z hz
  simpa only [mul_pow, coeff_centralRescale, smul_smul, mul_comm] using hz

variable [CompleteSpace A]

private theorem RepresentsAtZero.mul {f g : ℂ → A} {P Q : PowerSeries A}
    (hP : RepresentsAtZero f P) (hQ : RepresentsAtZero g Q) :
    RepresentsAtZero (fun z ↦ f z * g z) (P * Q) := by
  filter_upwards [hP, hQ] with z hz hw
  have hterm (n : ℕ) : z ^ n • coeff n (P * Q) =
      ∑ ij ∈ Finset.antidiagonal n, (z ^ ij.1 • coeff ij.1 P) * (z ^ ij.2 • coeff ij.2 Q) := by
    rw [coeff_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij]
  simp only [hterm]
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hz.1 hw.1
  refine ⟨hs, ?_⟩
  rw [← hz.2.tsum_eq, ← hw.2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hz.1 hw.1]
  exact hs.of_norm.hasSum

omit [NormedAlgebra ℂ A] in
private theorem eventually_isUnit_at_zero {f : ℂ → A} (hf : ContinuousAt f 0)
    (hf₀ : f 0 = 1) : ∀ᶠ z in 𝓝 (0 : ℂ), IsUnit (f z) := by
  change f ⁻¹' {a | IsUnit a} ∈ 𝓝 (0 : ℂ)
  apply hf.preimage_mem_nhds
  rw [hf₀]
  exact Units.nhds (1 : Aˣ)

private theorem RepresentsAtZero.inverse {f : ℂ → A} {P : (PowerSeries A)ˣ}
    (hP : RepresentsAtZero f (P : PowerSeries A)) (hf₀ : f 0 = 1) :
    RepresentsAtZero (Ring.inverse ∘ f) (↑P⁻¹ : PowerSeries A) := by
  have hf := hP.hasFPowerSeriesAt.analyticAt
  have hInv : AnalyticAt ℂ Ring.inverse (f 0) := by
    rw [hf₀]
    exact analyticAt_inverse (𝕜 := ℂ) (1 : Aˣ)
  obtain ⟨p, hp⟩ := hInv.comp hf
  have hQ := represents_of_hasFPowerSeriesAt hp
  have hPQ : (P : PowerSeries A) * mk p.coeff = 1 := by
    apply RepresentsAtZero.unique _ RepresentsAtZero.one
    apply (hP.mul hQ).congr
    filter_upwards [eventually_isUnit_at_zero hf.continuousAt hf₀] with z hz
    exact Ring.mul_inverse_cancel _ hz
  have hEq : mk p.coeff = (↑P⁻¹ : PowerSeries A) := by
    rw [← one_mul (mk p.coeff), ← Units.inv_mul P, mul_assoc, hPQ, mul_one]
  rwa [hEq] at hQ

private theorem represents_polygonMap {F : ℂ → A} {P : (PowerSeries A)ˣ}
    (hP : RepresentsAtZero F (P : PowerSeries A)) (hF₀ : F 0 = 1) (q : ℕ) :
    RepresentsAtZero (polygonMap q F) (↑(polygonSeries q P) : PowerSeries A) := by
  unfold polygonMap polygonSeries
  generalize List.range (2 * q - 1) = l
  induction l with
  | nil => exact RepresentsAtZero.one
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul]
    apply RepresentsAtZero.mul _ ih
    unfold alternatingFactor
    split_ifs
    · exact (hP.inverse hF₀).rescale _
    · exact hP.rescale _

/-- For each fixed order, the polygon product of an analytic function with `F 0 = 1`
is analytic on a disk of radius `r ≤ ρ`. Each factor is a unit on that disk, and the error on
the closed disk of half the radius is bounded by `C * ‖z‖ ^ q` for some `C > 0`. -/
theorem analyticOnNhd_polygonMap_norm_sub_one_le {q : ℕ} (hq : 2 ≤ q) {F : ℂ → A}
    (hF : AnalyticAt ℂ F 0) (hF₀ : F 0 = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ ρ ∧ 0 < C ∧
      AnalyticOnNhd ℂ (polygonMap q F) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ j, IsUnit (F ((polygonNode q j : ℂ) * z))) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) (r / 2), ‖polygonMap q F z - 1‖ ≤ C * ‖z‖ ^ q := by
  obtain ⟨p, hp⟩ := hF
  have hp₀ : constantCoeff (mk p.coeff) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, FormalMultilinearSeries.coeff,
      hp.coeff_zero, hF₀]
  let P := unitOfConstantCoeffOne (mk p.coeff) hp₀
  let W : PowerSeries A := ↑(polygonSeries q P)
  have h : HasFPowerSeriesAt (polygonMap q F) (asMultilinear W) 0 :=
    (represents_polygonMap (P := P) (represents_of_hasFPowerSeriesAt hp) hF₀ q).hasFPowerSeriesAt
  have hW (n : ℕ) (hn : n < q) : coeff n W = coeff n (1 : PowerSeries A) := by
    have hc := coeff_polygonSeries_sub_one_eq_zero hq P hp₀ hn
    simpa only [map_sub, sub_eq_zero] using hc
  have hpartial (z : ℂ) : (asMultilinear W).partialSum q z = 1 := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_eq_single 0]
    · rw [asMultilinear_apply, hW 0 (by lia : 0 < q)]
      simp
    · intro n hn hn₀
      rw [asMultilinear_apply, hW n (Finset.mem_range.mp hn)]
      simp [coeff_one, hn₀]
    · simp [show 0 < q by lia]
  have hO : (fun z ↦ polygonMap q F z - 1) =O[𝓝 (0 : ℂ)] (fun z ↦ ‖z‖ ^ q) := by
    simpa only [zero_add, hpartial] using h.isBigO_sub_partialSum_pow q
  obtain ⟨C, hC, hbound⟩ := hO.exists_pos
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ (polygonMap q F) z ∧ IsUnit (F z) ∧
        ‖polygonMap q F z - 1‖ ≤ C * ‖z‖ ^ q := by
    filter_upwards [h.analyticAt.eventually_analyticAt,
      eventually_isUnit_at_zero hp.analyticAt.continuousAt hF₀, isBigOWith_iff.mp hbound]
      with z hz hunit hzbound
    exact ⟨hz, hunit, by simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ q)]
      using hzbound⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min ρ δ
  have hr : 0 < r := lt_min hρ hδ
  have hrδ : r ≤ δ := min_le_right _ _
  refine ⟨r, C, hr, min_le_left _ _, hC, ?_, ?_, ?_⟩
  · exact fun z hz ↦ (hball (Metric.ball_subset_ball hrδ hz)).1
  · intro z hz j
    have hnode := polygonNode_mem_Icc q j
    have hz' : (polygonNode q j : ℂ) * z ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnode.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hnode.2).trans_lt (hz.trans_le hrδ)
    exact (hball hz').2.1
  · intro z hz
    have hzδ : z ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      exact hz.trans_lt (by linarith)
    exact (hball hzδ).2.2

end FQFP
