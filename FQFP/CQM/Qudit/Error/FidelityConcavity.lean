/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch9/Theorem9_7.lean: State.sum_sqrt_mul_fidelity_le_fidelity_mix becomes
Density.sum_sqrt_mul_fidelity_le_fidelity_mixture. The local proof uses labelled
purifications with separate weights in place of the block rows in
ToMathlib/Analysis/InnerProductSpace/UhlmannMixture.lean
(ContinuousLinearMap.traceNorm_cfc_sqrt_mul_cfc_sqrt_sum_ge).
AxQM/NC/Ch9/Exercise9_19.lean: State.sum_mul_fidelity_le_fidelity_mix gives the
equal-weight specialization used in Density.sum_mul_fidelity_le_fidelity_mixture.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.FidelityChannel
public import FQFP.CQM.Qudit.State.Purification.Mixture
public import FQFP.CQM.Qudit.Channel.Ensemble

/-!
# Strong concavity of mixed-state fidelity

For unsquared `Density.fidelity`, mixing two families with different probabilities
gives at least the sum of fidelities weighted by the geometric means of the probabilities.
Phase-aligned Uhlmann purifications are combined with orthogonal labels, and the
auxiliary system is then discarded. The proof allows singular states and zero weights.
The binary statement is Watrous, *The Theory of Quantum Information*, Corollary 3.26.

## Main results

* `Qudit.Density.sum_sqrt_mul_fidelity_le_fidelity_mixture`: strong concavity for two priors.
* `Qudit.Density.sum_mul_fidelity_le_fidelity_mixture`: joint concavity for finite probability
  mixtures.
* `Qudit.Density.mul_fidelity_add_le_fidelity_mix`: the binary joint-concavity inequality.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace Qudit.Density

noncomputable section

variable {H : Qudit}

/-- Strong concavity of root fidelity, Nielsen and Chuang, Theorem 9.7, Eq. (9.92). -/
theorem sum_sqrt_mul_fidelity_le_fidelity_mixture {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) (ρ σ : ι → Density H) :
    ∑ i, Real.sqrt (p i * q i) * (ρ i).fidelity (σ i) ≤
      (mixture p hp hps ρ).fidelity (mixture q hq hqs σ) := by
  classical
  choose φ hφ he using fun i => (ρ i).exists_purification_inner_eq_fidelity (σ i)
    (ρ i).purify (ρ i).partialTraceRight_pure_purify (LinearMap.finrank_range_le (σ i).op)
  let b : OrthonormalBasis ι ℂ (std (Fintype.card ι)).state :=
    (ZBasis (Fintype.card ι)).reindex (Fintype.equivFin ι).symm
  let ψ := UnitState.purifyMixture b p hp hps (fun i => (ρ i).purify)
  let χ := UnitState.purifyMixture b q hq hqs φ
  have hi : inner ℂ ψ.val χ.val =
      (∑ i, Real.sqrt (p i * q i) * (ρ i).fidelity (σ i) : ℝ) := by
    rw [UnitState.inner_purifyMixture_eq_sum_sqrt_mul, Complex.ofReal_sum]
    simp only [he, Complex.ofReal_mul]
  have h := (Complex.re_le_norm _).trans
    ((norm_inner_le_fidelity_partialTraceRight ψ χ).trans (fidelity_le_partialTraceRight _ _))
  rw [hi, Complex.ofReal_re, UnitState.partialTraceRight_pure_purifyMixture,
    UnitState.partialTraceRight_pure_purifyMixture] at h
  rw [← QuantumChannel.map_partialTraceRight, ← QuantumChannel.map_partialTraceRight,
    QuantumChannel.map_mixture, QuantumChannel.map_mixture] at h
  simpa only [QuantumChannel.map_partialTraceRight, partialTraceRight_pure_purify, hφ] using h

/-- Joint concavity of unsquared fidelity for arbitrary finite probability mixtures. -/
theorem sum_mul_fidelity_le_fidelity_mixture {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ρ σ : ι → Density H) :
    ∑ i, w i * (ρ i).fidelity (σ i) ≤
      (mixture w hw hs ρ).fidelity (mixture w hw hs σ) := by
  simpa only [← sq, Real.sqrt_sq (hw _)] using
    sum_sqrt_mul_fidelity_le_fidelity_mixture w w hw hw hs hs ρ σ

/-- Joint concavity of unsquared fidelity under binary mixing with the same weight. -/
theorem mul_fidelity_add_le_fidelity_mix (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (ρ₀ ρ₁ σ₀ σ₁ : Density H) :
    p * ρ₀.fidelity σ₀ + (1 - p) * ρ₁.fidelity σ₁ ≤
      (mix p hp₀ hp₁ ρ₀ ρ₁).fidelity (mix p hp₀ hp₁ σ₀ σ₁) := by
  have hw : ∀ i : Fin 2, 0 ≤ ![p, 1 - p] i := by
    intro i
    fin_cases i
    · exact hp₀
    · exact sub_nonneg.mpr hp₁
  have hs : ∑ i : Fin 2, ![p, 1 - p] i = 1 := by simp
  have h := sum_mul_fidelity_le_fidelity_mixture ![p, 1 - p] hw hs ![ρ₀, ρ₁] ![σ₀, σ₁]
  rw [mixture_fin_two p hp₀ hp₁, mixture_fin_two p hp₀ hp₁] at h
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end

end Qudit.Density
