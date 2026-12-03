/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Growth
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Sweep.Finite

/-!
# Strang sweep errors in terms of commutator growth

The degree-two Lie filtration controls the outermost bracket in each cubic Strang error.
This retains the pairwise commutator sum in the cutoff bound of Murota, Dai and Koczor.
-/

@[expose] public section

namespace TrotterError

open Finset
attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

private lemma lie_generator_pair_mem (H : Fin m → A) (i j : Fin m) :
    ⁅H j, H i⁆ ∈ commutatorFiltration (𝕜 := ℂ) H 2 := by
  simpa using ((CommutatorWord.mk i []).snoc j).eval_mem_commutatorFiltration H
    (by rfl : ((CommutatorWord.mk i []).snoc j).degree ≤ 2)

private lemma norm_lie_pair_le {H : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (i j k : Fin m) :
    ‖⁅H k, ⁅H j, H i⁆⁆‖ ≤ 4 * K * ‖⁅H j, H i⁆‖ := by
  convert hK.norm_lie_generator_le k (by decide : 0 < 2) (lie_generator_pair_mem H i j)
    using 1
  ring

variable [NormedAlgebra ℝ A]

omit [NormedAlgebra ℂ A] in
private lemma adPow_two_eq (X Y : A) : adPow X 2 Y = ⁅X, ⁅X, Y⁆⁆ := by
  simp only [ad_pow_succ, adPow, pow_zero, one_apply_eq_self]

private lemma norm_adPow_upperSum_two_le {H : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (i : Fin m) :
    ‖adPow (upperSum H i) 2 (H i)‖ ≤
      (m : ℝ) * (4 * K * ∑ j ∈ univ.filter (i < ·), ‖⁅H j, H i⁆‖) := by
  let s := univ.filter (i < ·)
  have hc : (s.card : ℝ) ≤ m := by
    exact_mod_cast (card_filter_le univ _).trans_eq (Fintype.card_fin m)
  have hnon : 0 ≤ 4 * K * ∑ j ∈ s, ‖⁅H j, H i⁆‖ := by positivity [hK.1]
  rw [adPow_two_eq, sum_lie, sum_lie]
  calc
    _ ≤ ∑ k ∈ s, ‖⁅H k, ∑ j ∈ s, ⁅H j, H i⁆⁆‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, (4 * K * ∑ j ∈ s, ‖⁅H j, H i⁆‖) := by
      apply sum_le_sum
      intro k _
      rw [lie_sum, mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_lie_pair_le hK i j k)
    _ = (s.card : ℝ) * (4 * K * ∑ j ∈ s, ‖⁅H j, H i⁆‖) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hnon

private lemma norm_adPow_generator_two_le {H : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) (i : Fin m) :
    ‖adPow (H i) 2 (upperSum H i)‖ ≤
      4 * K * ∑ j ∈ univ.filter (i < ·), ‖⁅H j, H i⁆‖ := by
  rw [adPow_two_eq, lie_sum, lie_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  simpa only [← lie_skew (H i) (H j), lie_neg, norm_neg] using norm_lie_pair_le hK i j i

/-- The Strang cubic error constant is at most `(2m + 1) α K / 6`. -/
lemma strangErrorConstant_le_of_growthBound {H : Fin m → A} {K : ℝ}
    (hK : IsCommutatorGrowthBound H K) :
    strangErrorConstant H ≤ ((2 * (m : ℝ) + 1) / 6) * pairCommutatorNormSum H * K := by
  unfold strangErrorConstant
  calc
    _ ≤ (∑ i, (m : ℝ) * (4 * K * ∑ j ∈ univ.filter (i < ·), ‖⁅H j, H i⁆‖)) / 12 +
        (∑ i, 4 * K * ∑ j ∈ univ.filter (i < ·), ‖⁅H j, H i⁆‖) / 24 := by
      gcongr with i
      · exact norm_adPow_upperSum_two_le hK i
      · exact norm_adPow_generator_two_le hK i
    _ = _ := by simp only [← mul_sum, pairCommutatorNormSum]; ring

variable [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A]

/-- Replacing the infinite Strang sweep by its tail-completed truncation costs at most
`(2m + 1) α K τ³ / 3` for any admissible commutator growth bound `K`. -/
lemma norm_finiteSweep_sub_infiniteSweep_le_of_growthBound {G : Fin m → A}
    (hG : ∀ i, star (G i) = -G i) {K δ : ℝ} (hK : IsCommutatorGrowthBound G K)
    (hδ : 0 < δ) (r : ℕ) :
    ‖(finiteSweep G hG δ r : A) - infiniteSweep G hG δ hδ‖ ≤
      ((2 * (m : ℝ) + 1) / 3) * pairCommutatorNormSum G * K * sweepTail δ r ^ 3 := by
  refine (norm_finiteSweep_sub_infiniteSweep_le G hG hδ r).trans ?_
  calc
    _ ≤ 2 * (((2 * (m : ℝ) + 1) / 6) * pairCommutatorNormSum G * K) * sweepTail δ r ^ 3 := by
      gcongr
      · exact pow_nonneg (sweepTail_pos δ r).le _
      · exact strangErrorConstant_le_of_growthBound hK
    _ = _ := by ring

/-- The cubic tail estimate at the least commutator growth scale. -/
lemma norm_finiteSweep_sub_infiniteSweep_le_commutatorGrowth (G : Fin m → A)
    (hG : ∀ i, star (G i) = -G i) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ‖(finiteSweep G hG δ r : A) - infiniteSweep G hG δ hδ‖ ≤
      ((2 * (m : ℝ) + 1) / 3) * pairCommutatorNormSum G * commutatorGrowth G * sweepTail δ r ^ 3 :=
  norm_finiteSweep_sub_infiniteSweep_le_of_growthBound hG
    (isCommutatorGrowthBound_commutatorGrowth G) hδ r

omit [NormedAlgebra ℝ A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A] in
/-- Multiplication by `-i` turns a self-adjoint family into the skew-adjoint generators
used by the sweep. -/
lemma star_neg_I_smul_of_selfAdjoint [StarModule ℂ A] {H : Fin m → A}
    (hH : ∀ i, star (H i) = H i) (i : Fin m) :
    star (((-Complex.I) • H) i) = -(((-Complex.I) • H) i) := by
  simp [StarModule.star_smul, hH]

/-- For self-adjoint Hamiltonian terms the cubic cutoff bound uses the pairwise commutator
sum and the growth scale of the Hamiltonians themselves. -/
lemma norm_finiteSweep_sub_infiniteSweep_le_hamiltonian [StarModule ℂ A] (H : Fin m → A)
    (hH : ∀ i, star (H i) = H i) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ‖(finiteSweep ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) δ r : A) -
      infiniteSweep ((-Complex.I) • H) (star_neg_I_smul_of_selfAdjoint hH) δ hδ‖ ≤
      ((2 * (m : ℝ) + 1) / 3) * pairCommutatorNormSum H * commutatorGrowth H *
        sweepTail δ r ^ 3 := by
  simpa only [pairCommutatorNormSum_smul, commutatorGrowth_smul, norm_neg, Complex.norm_I,
    one_pow, one_mul] using
    norm_finiteSweep_sub_infiniteSweep_le_commutatorGrowth ((-Complex.I) • H)
      (star_neg_I_smul_of_selfAdjoint hH) hδ r

end TrotterError
