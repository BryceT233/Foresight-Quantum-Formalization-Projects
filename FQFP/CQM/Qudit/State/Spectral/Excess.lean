/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/StateMajorization.lean: the doubly stochastic matrix of squared
overlaps used to bound the diagonal by the spectrum.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.State.Spectral.FunctionalCalculus
public import FQFP.CQM.Qudit.State.Composite.Schmidt
public import FQFP.Analysis.Convex.Majorization

/-!
# Spectral excess above a threshold

The sum of the positive parts of the eigenvalues minus a threshold is convex under
mixing. At nonnegative thresholds it ignores zero eigenvalues, so it compares spectra
on systems of different dimensions without choosing a common basis.
-/

@[expose] public noncomputable section

open Matrix
open CategoryTheory MonoidalCategory DaggerCategory

namespace Qudit

variable {H K : Qudit} {ι : Type*} [Fintype ι]

/-- The diagonal of a density operator in any orthonormal basis is majorized by its spectrum.
The squared overlaps of the two bases form a doubly stochastic matrix. -/
theorem Density.majorize_diagonal (ρ : Density H)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ H.state)) ℂ H.state) :
    _root_.Majorize (fun k => (inner ℂ (b k) (ρ.op (b k))).re) ρ.eigenvalue := by
  let D := Matrix.of fun k l => ‖inner ℂ (ρ.eigenbasis l) (b k)‖ ^ 2
  have hD : D ∈ doublyStochastic ℝ _ := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _, ?_, ?_⟩
    · intro k
      simp only [D, Matrix.of_apply, ρ.eigenbasis.sum_sq_norm_inner_right, b.norm_eq_one, one_pow]
    · intro l
      simp only [D, Matrix.of_apply, b.sum_sq_norm_inner_left, ρ.eigenbasis.norm_eq_one, one_pow]
  refine majorize_iff_exists_doublyStochastic.mpr ⟨D, hD, ?_⟩
  funext k
  rw [Operator.re_inner_apply_eq_sum_of_eigenbasis ρ.eigenbasis ρ.op ρ.eigenvalue
    ρ.apply_eigenbasis]
  simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, mul_comm]

/-- Total mass of the spectrum above the level `t`, measured from that level. -/
def Density.spectralExcess (ρ : Density H) (t : ℝ) : ℝ :=
  ∑ i, max (ρ.eigenvalue i - t) 0

private lemma excess_average_le (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (t : ℝ) : max ((∑ i, w i * x i) - t) 0 ≤ ∑ i, w i * max (x i - t) 0 := by
  apply max_le
  · calc
      _ = ∑ i, w i * (x i - t) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)

/-- The diagonal in any orthonormal basis has no more excess than the spectrum. -/
theorem Density.diagonal_excess_le (ρ : Density H)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ H.state)) ℂ H.state) (t : ℝ) :
    ∑ i, max ((inner ℂ (b i) (ρ.op (b i))).re - t) 0 ≤ ρ.spectralExcess t :=
  (ρ.majorize_diagonal b).tailSum_le t

/-- Spectral excess is convex under arbitrary finite mixtures. -/
theorem Ensemble.spectralExcess_mix_le (e : Ensemble H ι) (t : ℝ) :
    e.mix.spectralExcess t ≤ ∑ i, e.weight i * (e.state i).spectralExcess t := by
  let b := e.mix.eigenbasis
  let x (j : Fin (Module.finrank ℂ H.state)) (i : ι) :=
    (inner ℂ (b j) ((e.state i).op (b j))).re
  have he (j) : e.mix.eigenvalue j = ∑ i, e.weight i * x j i := by
    calc
      _ = (inner ℂ (b j) (e.mix.op (b j))).re := by
        simp only [b, Density.apply_eigenbasis, inner_smul_right, OrthonormalBasis.inner_eq_one,
          mul_one, Complex.ofReal_re]
      _ = _ := by
        simp only [e.op_mix, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
          inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul, x]
  calc
    _ ≤ ∑ j, ∑ i, e.weight i * max (x j i - t) 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [he]
      exact excess_average_le _ _ e.weight_nonneg e.sum_weight t
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((e.state i).diagonal_excess_le b t) (e.weight_nonneg i)

/-- A bound on the positive-weight components suffices to bound the mixture. -/
theorem Ensemble.spectralExcess_mix_le_of_forall (e : Ensemble H ι) {t r : ℝ}
    (h : ∀ i, e.weight i ≠ 0 → (e.state i).spectralExcess t ≤ r) :
    e.mix.spectralExcess t ≤ r := by
  apply (e.spectralExcess_mix_le t).trans
  calc
    _ ≤ ∑ i, e.weight i * r := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : e.weight i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left (h i hi) (e.weight_nonneg i)
    _ = _ := by rw [← Finset.sum_mul, e.sum_weight, one_mul]

namespace Density

/-- Nonnegative thresholds give the same excess for states with the same nonzero spectrum. -/
theorem spectralExcess_eq_of_nonzeroEigenvalues_eq {ρ : Density H} {σ : Density K}
    (h : ρ.nonzeroEigenvalues = σ.nonzeroEigenvalues) {t : ℝ} (ht : 0 ≤ t) :
    ρ.spectralExcess t = σ.spectralExcess t := by
  have hf : max (0 - t) 0 = 0 := by simp [ht]
  simp only [spectralExcess, sum_eigenvalue_eq_sum_nonzeroEigenvalues _ (fun x => max (x - t) 0)
    hf, h]

/-- Isometric embeddings add only zero eigenvalues. -/
theorem spectralExcess_map (ρ : Density H) (V : H ⟶ K) [IsIsometry V] {t : ℝ} (ht : 0 ≤ t) :
    (ρ.map V).spectralExcess t = ρ.spectralExcess t :=
  spectralExcess_eq_of_nonzeroEigenvalues_eq (ρ.nonzeroEigenvalues_map_isometry V) ht

/-- Either marginal of a pure state gives the same excess at every nonnegative level. -/
theorem spectralExcess_partialTrace_eq {ρ : Density (H ⊗ K)} (hρ : ρ.IsPure) {t : ℝ} (ht : 0 ≤ t) :
    ρ.partialTraceRight.spectralExcess t = ρ.partialTraceLeft.spectralExcess t :=
  spectralExcess_eq_of_nonzeroEigenvalues_eq
    hρ.nonzeroEigenvalues_partialTraceRight_eq_partialTraceLeft ht

end Density

end Qudit
