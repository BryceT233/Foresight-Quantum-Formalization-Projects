/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.Holevo.Mixing
public import FQFP.CQM.Qudit.Entropy.VonNeumann.ArakiLieb
public import FQFP.CQM.Qudit.Entropy.VonNeumann.Continuity
public import FQFP.CQM.Qudit.Error.StateDifference
public import FQFP.CQM.Qudit.Classical.Entropy
import FQFP.CQM.Qudit.Error.Channel
import Mathlib.Tactic.FinCases

/-! # Continuity of conditional entropy with an arbitrary reference

Andreas Winter, *Tight uniform continuity bounds for quantum entropies*, Lemma 2
(https://arxiv.org/abs/1507.07775). We use the general quantum bound with natural
logarithms. The common mixture argument works directly with a trace distance tolerance,
even above one. The dimension of the conditioning system does not enter the estimate.
-/

public section

open CategoryTheory MonoidalCategory Real

namespace Qudit.Density

variable {H K : Qudit} (ρ σ : Density (H ⊗ K))

/-- The entropy of the left marginal bounds conditional entropy in both directions. -/
theorem abs_conditionalEntropy_le :
    |ρ.conditionalEntropy| ≤ ρ.partialTraceRight.vonNeumannEntropy := by
  refine abs_le.mpr ⟨?_, ρ.conditionalEntropy_le_entropy⟩
  unfold conditionalEntropy
  linarith [(abs_le.mp ρ.abs_sub_marginal_entropy_le).1]

/-- The conditional entropy gain from mixing two states lies between zero and the
binary entropy of the mixing probability. -/
theorem conditionalEntropy_mix_mem_Icc (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (mix p hp₀ hp₁ ρ σ).conditionalEntropy -
      (p * ρ.conditionalEntropy + (1 - p) * σ.conditionalEntropy) ∈
        Set.Icc 0 (binEntropy p) := by
  let e := Ensemble.ofWeights ![p, 1 - p] (by
    intro i
    fin_cases i
    · exact hp₀
    · exact sub_nonneg.mpr hp₁) (by simp) ![ρ, σ]
  have hm : e.mix = mix p hp₀ hp₁ ρ σ := mixture_fin_two p hp₀ hp₁ ρ σ
  have hl := e.sum_conditionalEntropy_le
  have hu := e.conditionalEntropy_mix_le
  rw [hm, Fin.sum_univ_two] at hl hu
  rw [e.distribution.shannonEntropy_fin_two] at hu
  exact ⟨sub_nonneg.mpr hl, sub_le_iff_le_add'.mpr hu⟩

private lemma sub_conditionalEntropy_le_of_traceDistance_le {ε : ℝ}
    (h : ρ.traceDistance σ ≤ ε) :
    ρ.conditionalEntropy - σ.conditionalEntropy ≤
      2 * ε * log (Module.finrank ℂ H.state) + (1 + ε) * binEntropy (ε / (1 + ε)) := by
  have hε := (ρ.traceDistance_nonneg σ).trans h
  obtain ⟨hp, α, β, he⟩ := ρ.exists_common_mix_of_traceDistance_le σ h
  have hl := (α.conditionalEntropy_mix_mem_Icc ρ _ hp.1 hp.2).1
  have hu := (β.conditionalEntropy_mix_mem_Icc σ _ hp.1 hp.2).2
  rw [he] at hl
  have hb := (sub_nonneg.mp hl).trans (sub_le_iff_le_add.mp hu)
  have hc : 1 - ε / (1 + ε) = 1 / (1 + ε) := by
    field_simp
    ring
  rw [hc] at hb
  have hw := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 + ε by positivity)
  have ha := α.abs_conditionalEntropy_le.trans α.partialTraceRight.vonNeumannEntropy_le_log_finrank
  have hb' := β.abs_conditionalEntropy_le.trans β.partialTraceRight.vonNeumannEntropy_le_log_finrank
  have hd : 1 + ε ≠ 0 := by positivity
  simp only [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd, one_mul] at hw
  linarith only [hw, mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hε,
    mul_le_mul_of_nonneg_left (abs_le.mp hb').2 hε]

/-- Winter's conditional entropy continuity bound (Lemma 2) for arbitrary mixed states. -/
theorem abs_sub_conditionalEntropy_le_of_traceDistance_le {ε : ℝ} (h : ρ.traceDistance σ ≤ ε) :
    |ρ.conditionalEntropy - σ.conditionalEntropy| ≤
      2 * ε * log (Module.finrank ℂ H.state) + (1 + ε) * binEntropy (ε / (1 + ε)) := by
  rw [abs_sub_le_iff]
  exact ⟨ρ.sub_conditionalEntropy_le_of_traceDistance_le σ h,
    σ.sub_conditionalEntropy_le_of_traceDistance_le ρ ((σ.traceDistance_comm ρ).trans_le h)⟩

/-- Continuity of mutual information in terms of just the dimension of the left system. -/
theorem abs_sub_mutualInfo_le_of_traceDistance_le {ε : ℝ} (h : ρ.traceDistance σ ≤ ε) :
    let d := Module.finrank ℂ H.state
    |ρ.mutualInfo - σ.mutualInfo| ≤ qaryEntropy d (min ε (1 - 1 / d)) +
      (2 * ε * log d + (1 + ε) * binEntropy (ε / (1 + ε))) := by
  dsimp only
  rw [mutualInfo_eq_sub_conditionalEntropy, mutualInfo_eq_sub_conditionalEntropy,
    sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (ρ.partialTraceRight.abs_sub_vonNeumannEntropy_le_of_traceDistance_le σ.partialTraceRight
      ((ρ.traceDistance_partialTraceRight_le σ).trans h))
    (ρ.abs_sub_conditionalEntropy_le_of_traceDistance_le σ h))

end Qudit.Density
