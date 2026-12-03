/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Evolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transport under countable expansions in commutator words

Conjugation by the exact physical evolution turns even a finite correction into
an infinite sum of words. Finite subsums converge after time ordering under an
integrable majorant. This preserves the cubic insertion estimate.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset Filter MeasureTheory Set NormedSpace
open scoped Topology Interval RealScalar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

private theorem tendsto_timeOrderedExp_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (F : ι → ℝ → A) (G : ℝ → A) (hF : ∀ i, Continuous (F i))
    (hG : Continuous G) {a b : ℝ} (g : ℝ → ℝ) (hg : IntervalIntegrable g volume a b)
    (hbd : ∀ i t, t ∈ Ι a b → ‖F i t‖ ≤ g t)
    (hl : ∀ t ∈ Ι a b, Tendsto (fun i ↦ F i t) l (𝓝 (G t))) :
    Tendsto (fun i ↦ timeOrderedExp (F i) a b) l (𝓝 (timeOrderedExp G a b)) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hi (k : ℝ → ℝ)
      (D : ι → ℝ → ℝ) (hD : ∀ i, Continuous (D i))
      (hb : ∀ i t, t ∈ Ι a b → ‖D i t‖ ≤ g t + ‖G t‖)
      (hlim : ∀ t ∈ Ι a b, Tendsto (fun i ↦ D i t) l (𝓝 (k t))) :
      Tendsto (fun i ↦ ∫ t in a..b, D i t) l (𝓝 (∫ t in a..b, k t)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun i ↦ (hD i).aestronglyMeasurable)
      (.of_forall fun i ↦ ae_of_all _ fun t ht ↦ hb i t ht)
      (hg.add (hG.norm.intervalIntegrable a b)) (ae_of_all _ hlim)
  have he := hi 0 (fun i t ↦ ‖F i t - G t‖) (fun i ↦ ((hF i).sub hG).norm)
    (fun i t ht ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le ..).trans (add_le_add (hbd i t ht) le_rfl))
    (fun t ht ↦ by simpa using ((hl t ht).sub_const (G t)).norm)
  have hs := hi (fun t ↦ ‖G t‖ + ‖G t‖)
    (fun i t ↦ ‖F i t‖ + ‖G t‖) (fun i ↦ (hF i).norm.add hG.norm)
    (fun i t ht ↦ by
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      gcongr; exact hbd i t ht)
    (fun t ht ↦ (hl t ht).norm.add_const _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [NormedAlgebra.ext_real (NormedAlgebra.complexToReal (A := A)) (normedAlgebraReal A)]
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (.of_forall fun i ↦ timeOrderedExp_dist_le _ _ (hF i) hG a b)
  simpa using he.abs.mul ((Real.continuous_exp.tendsto _).comp hs.abs)

/-- Countable cubic expansions may be used for both the generator and the insertion.
The integrable function `g` majorizes the weight density on the integration interval.
Only its integral enters the denominator. -/
theorem norm_timeOrderedExp_conj_cubic_le_of_hasSum {ι κ : Type*} [Countable ι]
    {m : ℕ} (H : Fin m → A) {K : ℝ} (hK : IsCommutatorGrowthBound H K) (hK₀ : 0 < K)
    (w : ι → CommutatorWord (Fin m)) (hw : ∀ i, 3 ≤ (w i).degree)
    (γ : ι → ℝ → ℂ) (hc : ∀ i, Continuous (γ i))
    (G : ℝ → A) (hG : Continuous G) (hg : ∀ t, HasSum (fun i ↦ γ i t • (w i).eval H) (G t))
    {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) (hgc : IntervalIntegrable g volume a b)
    (hweight : ∀ s ∈ Icc a b, ∀ I : Finset ι, ∑ i ∈ I, ‖γ i s‖ * (w i).growthWeight K 1 ≤ g s)
    (hL : (∫ s in a..b, g s) < 1)
    (v : κ → CommutatorWord (Fin m)) (hv : ∀ i, 3 ≤ (v i).degree) (x : κ → ℂ) {X : A}
    (hX : HasSum (fun i ↦ x i • (v i).eval H) X) {B : ℝ}
    (hB : ∀ I : Finset κ, ∑ i ∈ I, ‖x i‖ * (v i).growthWeight K 1 ≤ B) :
    ‖timeOrderedExp G a b * X * timeOrderedExp G b a‖ ≤
      pairCommutatorNormSum H / (12 * K ^ 2 * (1 - ∫ s in a..b, g s)) * B := by
  classical
  let d := pairCommutatorNormSum H / (12 * K ^ 2)
  have hd : 0 ≤ d := div_nonneg (pairCommutatorNormSum_nonneg H) (by positivity)
  let F (I : Finset ι) (s : ℝ) := ∑ i ∈ I, γ i s • (w i).eval H
  have hF I : Continuous (F I) := continuous_finsetSum _ fun i _ ↦ (hc i).smul continuous_const
  have hbound I t (ht : t ∈ Icc a b) : ‖F I t‖ ≤ d * g t := by
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hweight t ht I) hd)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hh := hK.mul_norm_eval_le_of_three_le (w i) (hw i)
    have hwe : 1 ≤ Real.exp (1 * (w i).degree) := Real.one_le_exp (by positivity)
    rw [norm_smul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change _ ≤ d * (Real.exp _ * _ * _)
    calc
      _ ≤ d * ((w i).degree.factorial * (2 * K) ^ (w i).degree) := by
        dsimp only [d]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith only [hh]
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left (Nat.cast_nonneg _) hwe
  have ht (a' b' : ℝ) (he : Ι a' b' = Ioc a b) (hi : IntervalIntegrable g volume a' b') :
      Tendsto (fun I ↦ timeOrderedExp (F I) a' b') atTop (𝓝 (timeOrderedExp G a' b')) :=
    tendsto_timeOrderedExp_of_dominated F G hF hG _ (hi.const_mul d)
      (fun I t ht ↦ hbound I t (Ioc_subset_Icc_self (he ▸ ht))) (fun t _ ↦ hg t)
  have hforward := ht a b (uIoc_of_le hab) hgc
  have hreverse := ht b a (by rw [uIoc_comm, uIoc_of_le hab]) hgc.symm
  apply le_of_tendsto (hX.const_mul _ |>.mul_const _ |>.norm)
  filter_upwards with S
  apply le_of_tendsto ((hforward.mul_const _).mul hreverse).norm
  filter_upwards with I
  let W (t : ℝ) := commutatorExpansionWeight (fun i : I ↦ w i) (fun i ↦ γ i t) K 1
  have hW : Continuous W := continuous_finsetSum _ fun i _ ↦ (hc _).norm.mul continuous_const
  have hi : (∫ t in a..b, W t) ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono_on hab (hW.intervalIntegrable a b) hgc fun t ht ↦ by
      change (∑ i : I, ‖γ i t‖ * (w i).growthWeight K 1) ≤ _
      rw [I.sum_coe_sort (fun i ↦ ‖γ i t‖ * (w i).growthWeight K 1)]
      exact hweight t ht I
  have hh := norm_timeOrderedExp_conj_cubic_le_of_growthBound H hK hK₀ (fun i : I ↦ w i)
    (fun i t ↦ γ i t) (fun i ↦ hc _) hab (hi.trans_lt hL) (fun i : S ↦ v i)
    (fun i ↦ x i) (fun i ↦ hv _)
  have hFI (s : ℝ) : (∑ i : I, γ i s • (w i).eval H) = F I s :=
    I.sum_coe_sort (fun i ↦ γ i s • (w i).eval H)
  simp only [hFI, S.sum_coe_sort (fun i ↦ x i • (v i).eval H)] at hh
  apply hh.trans
  have hpos := sub_pos.mpr hL
  apply mul_le_mul _ _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (by
    dsimp [CommutatorWord.growthWeight]; positivity))
    (by positivity [pairCommutatorNormSum_nonneg H])
  · apply div_le_div_of_nonneg_left (pairCommutatorNormSum_nonneg H)
      (by positivity)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hi 1) (by positivity)
  · rw [S.sum_coe_sort (fun i ↦ ‖x i‖ * (v i).growthWeight K 1)]
    exact hB S

end TrotterError
