/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/NC/Ch12/Theorem12_5.lean
Adapt typicalSubspace_bornProb_tendsto_one, typicalSubspaceDim_bounds and
smallSubspace_bornProb_le to tendsto_expectation_typicalProjection,
eventually_typicalSubspace_bounds and eventually_expectation_projection_lt.
Use FQFP's spectral variance bound and the projection estimates from TypicalTests
and Compression.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Entropy.VonNeumann.Typical
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Typical subspaces of a memoryless quantum source

Nielsen and Chuang, Theorem 12.5. Entropies and rates are in nats. The block
length is `n + 1`, as in the compression API. The dimension is the rank of the
actual projector, and the threshold in the converse is independent of the test.
-/

public section

open Filter
open scoped ComplexOrder Topology

namespace Qudit.Density

variable {H : Qudit}

/-- On the typical subspace, a positive test costs at most its trace times
the largest allowed eigenvalue of the state. -/
lemma expectation_compressed_le (ρ : Density H) (d : ℝ) {Q : Operator H}
    (hQ : 0 ≤ Q) :
    let P := ρ.typicalProjection d
    ρ.expectation (star P * Q * P) ≤ Real.exp (-ρ.vonNeumannEntropy + d) * Q.trace.re := by
  intro P
  rw [expectation_eq_sum_eigenvalue_mul_re_inner, Operator.trace,
    LinearMap.trace_eq_sum_inner _ ρ.eigenbasis, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hn := (LinearMap.nonneg_iff_isPositive.mp hQ).re_inner_nonneg_right (ρ.eigenbasis i)
  change ρ.eigenvalue i * (inner ℂ (ρ.eigenbasis i)
    (P.adjoint (Q (P (ρ.eigenbasis i))))).re ≤ _
  rw [LinearMap.adjoint_inner_right]
  dsimp only [P]
  rw [typicalProjection_apply_eigenbasis]
  by_cases hi : i ∈ ρ.typicalIndices d
  · rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_right (ρ.eigenvalue_le_of_mem_typicalIndices hi) hn
  · rw [ite_eq_right hi, inner_zero_left, Complex.zero_re, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le hn

/-- Weight of any small projection, splitting the spectral sum at the typical set. -/
theorem expectation_projection_le (ρ : Density H) (w : ℝ) (P : Operator H)
    (hp : IsStarProjection P) :
    ρ.expectation P ≤ 1 - ρ.expectation (ρ.typicalProjection w) +
      Real.exp (-ρ.vonNeumannEntropy + w) * Module.finrank ℂ (LinearMap.range P) := by
  have ht := ρ.expectation_compressed_le w hp.nonneg
  have htr := (LinearMap.IsIdempotentElem.isProj_range P hp.isIdempotentElem).trace
  rw [Operator.trace, htr, Complex.natCast_re] at ht
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← ρ.expectation_one, ← expectation_sub, ← expectation_add]
  rw [expectation_eq_sum_eigenvalue_mul_re_inner, expectation_eq_sum_eigenvalue_mul_re_inner]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (ρ.eigenvalue_nonneg i)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    LinearMap.star_eq_adjoint, inner_add_right, LinearMap.adjoint_inner_right,
    typicalProjection_apply_eigenbasis]
  split
  · simp
  · simp only [map_zero, inner_zero_left, add_zero, sub_zero]
    have h := (LinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hp.le_one)).re_inner_nonneg_right
      (ρ.eigenbasis i)
    simpa [inner_sub_right, sub_nonneg] using h

/-- The probability of missing the typical subspace tends to zero. -/
lemma typical_loss (ρ : Density H) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let σ := ρ.tensorCopies (n + 1)
      1 - σ.expectation (σ.typicalProjection ((n + 1 : ℝ) * δ)) < ε := by
  have hm : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => ρ.entropyVariance / ((n + 1 : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_mul_const_atTop_of_pos (sq_pos_of_pos hd)).mpr hm)
  filter_upwards [hv.eventually (gt_mem_nhds he)] with n hn
  dsimp only
  rw [expectation_typicalProjection]
  exact (ρ.one_sub_typical_weight_tensorPower_le n hd).trans_lt hn

/-- The probability of the typical outcome tends to one. -/
theorem tendsto_expectation_typicalProjection (ρ : Density H) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n : ℕ => let σ := ρ.tensorCopies (n + 1)
      σ.expectation (σ.typicalProjection ((n + 1 : ℝ) * δ))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ρ.typical_loss hd he] with n hn
  let σ := ρ.tensorCopies (n + 1)
  have h : σ.expectation (σ.typicalProjection ((n + 1 : ℝ) * δ)) ≤ 1 := by
    rw [expectation_typicalProjection]
    exact (Finset.sum_le_univ_sum_of_nonneg σ.eigenvalue_nonneg).trans_eq σ.sum_eigenvalue
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  exact hn

/-- Finite-block rank estimate in terms of the actual retained probability. -/
theorem typicalProjection_rank_bounds (ρ : Density H) (w : ℝ) :
    let P := ρ.typicalProjection w
    ρ.expectation P * Real.exp (ρ.vonNeumannEntropy - w) ≤
        (Module.finrank ℂ (LinearMap.range P) : ℝ) ∧
      (Module.finrank ℂ (LinearMap.range P) : ℝ) ≤ Real.exp (ρ.vonNeumannEntropy + w) := by
  dsimp only
  rw [finrank_range_typicalProjection]
  refine ⟨?_, ρ.card_typicalIndices_le w⟩
  rw [expectation_typicalProjection, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv,
    ← Real.exp_neg, neg_sub, sub_eq_neg_add, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hi => ρ.eigenvalue_le_of_mem_typicalIndices hi

/-- Typical probability and both dimension bounds hold at the same block lengths. -/
theorem eventually_typicalSubspace_bounds (ρ : Density H) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let σ := ρ.tensorCopies (n + 1)
      let P := σ.typicalProjection ((n + 1 : ℝ) * δ)
      1 - ε ≤ σ.expectation P ∧
      (1 - ε) * Real.exp ((n + 1 : ℝ) * (ρ.vonNeumannEntropy - δ)) ≤
        (Module.finrank ℂ (LinearMap.range P) : ℝ) ∧
      (Module.finrank ℂ (LinearMap.range P) : ℝ) ≤
        Real.exp ((n + 1 : ℝ) * (ρ.vonNeumannEntropy + δ)) := by
  filter_upwards [ρ.typical_loss hd he] with n hn
  have h := (ρ.tensorCopies (n + 1)).typicalProjection_rank_bounds ((n + 1 : ℝ) * δ)
  dsimp only at hn h ⊢
  rw [vonNeumannEntropy_tensorPower, ← mul_sub, ← mul_add] at h
  have hm := sub_le_comm.mp hn.le
  exact ⟨hm, (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans h.1, h.2⟩

/-- Every subspace of rate below entropy has small weight, uniformly in the projection. -/
theorem eventually_expectation_projection_lt (ρ : Density H) {R ε : ℝ}
    (hr : R < ρ.vonNeumannEntropy) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Operator (Qudit.tensorCopies H (n + 1)), IsStarProjection P →
      (Module.finrank ℂ (LinearMap.range P) : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) →
        (ρ.tensorCopies (n + 1)).expectation P < ε := by
  let δ := (ρ.vonNeumannEntropy - R) / 2
  have hd := half_pos (sub_pos.mpr hr)
  have hm : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => Real.exp ((n + 1 : ℝ) * -δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg (neg_neg_of_pos hd)).mpr hm)
  filter_upwards [ρ.typical_loss hd (half_pos he),
    hx.eventually (gt_mem_nhds (half_pos he))] with n hl hx'
  intro P hp hk
  refine ((ρ.tensorCopies (n + 1)).expectation_projection_le ((n + 1 : ℝ) * δ) P hp).trans_lt
    ((add_lt_add hl (lt_of_le_of_lt ?_ hx')).trans_eq (add_halves ε))
  refine (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, vonNeumannEntropy_tensorPower]
  congr 1
  unfold δ
  ring

end Qudit.Density
