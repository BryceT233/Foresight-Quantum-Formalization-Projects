/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.Commutator.Growth
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Symmetric.CenteredLocalError
public import FQFP.Algebra.BigOperators.FinAntidiagonal

/-!
# Complex conjugation by a prefix of Strang stages

The finite commutator expansion is applied to complex-scaled physical letters at
unit real time. Its remainder has a size-dependent exponential for each finite
truncation, but tends to zero inside the growth disk. The resulting bound only
involves the physical commutators.
-/

@[expose] public noncomputable section

namespace TrotterError

open Finset NormedSpace Filter
open scoped RealScalar Topology
attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {m d : ℕ}

private theorem scaled_layers (H : Fin m → A) (z : ℂ) (i : Fin m) (l : List (Fin m)) :
    nestedCommOfList (H i) (l.map (fun j ↦ z • H j)) =
      z ^ l.length • (CommutatorWord.mk i l).eval H := by
  induction l using List.reverseRecOn with
  | nil => simp [nestedCommOfList]
  | append_singleton l j ih =>
    simp only [List.map_append, List.map_singleton, nestedCommOfList_append, ih,
      List.length_append, List.length_singleton, pow_succ]
    change ⁅z • H j, z ^ l.length • (CommutatorWord.mk i l).eval H⁆ =
      (z ^ l.length * z) • ((CommutatorWord.mk i l).snoc j).eval H
    rw [CommutatorWord.eval_snoc, smul_lie, lie_smul, smul_smul, mul_comm]

private theorem norm_scaled_adSequence (H : Fin m → A) (f : Fin d → Fin m) (i : Fin m)
    {K : ℝ} (hK : IsCommutatorGrowthBound H K) (z : ℂ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin d → ℕ) (hk : k ∈ finAntidiagonal d n) :
    ‖adSequence (fun j ↦ z • H (f j)) k (H i)‖ ≤
      ‖z‖ ^ n * (pairCommutatorNormSum H * (2 * K) ^ (n - 1) * n.factorial) := by
  let l := layersOf f k
  have hl : l.length = n := (layersOf_length _ _).trans (mem_finAntidiagonal.mp hk)
  rw [adSequence_eq_nestedCommOfList]
  change ‖nestedCommOfList (H i) (layersOf ((fun j ↦ z • H j) ∘ f) k)‖ ≤ _
  rw [layersOf_map (fun j ↦ z • H j) f k, scaled_layers, norm_smul,
    norm_pow, hl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (CommutatorWord.mk i l).degree = n + 1 := by rw [CommutatorWord.degree, hl]
  have hh := hK.norm_eval_le_of_two_le (CommutatorWord.mk i l) (by lia)
  simpa only [he, Nat.add_one_sub_one, show n + 1 - 2 = n - 1 by lia] using hh

private theorem alpha_scaled_le (H : Fin m → A) (f : Fin d → Fin m) (i : Fin m)
    {K : ℝ} (hK : IsCommutatorGrowthBound H K) (z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    αCommConj (fun j ↦ z • H (f j)) (H i) n / n.factorial ≤
      (d * ‖z‖) ^ n * pairCommutatorNormSum H * (2 * K) ^ (n - 1) := by
  have hm : ∑ k ∈ finAntidiagonal d n, (Nat.multinomial univ k : ℝ) = (d : ℝ) ^ n := by
    simpa [finAntidiagonal_eq_piAntidiag_univ] using
      (sum_pow_eq_sum_piAntidiag (univ : Finset (Fin d)) (fun _ ↦ (1 : ℝ)) n).symm
  rw [div_le_iff₀ (by positivity), αCommConj]
  calc
    _ ≤ ∑ k ∈ finAntidiagonal d n, (Nat.multinomial univ k : ℝ) * (‖z‖ ^ n *
        (pairCommutatorNormSum H * (2 * K) ^ (n - 1) * n.factorial)) := by
      exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (norm_scaled_adSequence H f i hK z hn k hk) (by positivity)
    _ = _ := by rw [← sum_mul, hm, mul_pow]; ring

/-- At every degree the norm of the conjugation coefficient is bounded by the multinomial
commutator constant divided by the degree factorial. -/
theorem norm_conjCoeff_le_div_factorial (Z : Fin d → A) (B : A) (n : ℕ) :
    ‖conjCoeff Z B n‖ ≤ αCommConj Z B n / n.factorial := by
  rw [conjCoeff, αCommConj, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have he := Nat.multinomial_spec (s := (univ : Finset (Fin d))) (f := k)
  rw [mem_finAntidiagonal.mp hk] at he
  have h : (∏ i : Fin d, ((k i).factorial : ℝ)) * (Nat.multinomial univ k : ℝ) = n.factorial := by
    exact_mod_cast he
  apply le_of_eq
  field_simp
  linear_combination -‖adSequence Z k B‖ * h

variable [NormedAlgebra ℚ A] [CompleteSpace A] [NormOneClass A]

/-- After removing the first two Taylor coefficients of a complex prefix conjugation,
its quadratic remainder has a prefactor independent of the total generator norm. -/
theorem norm_multiConj_sub_linear_le_of_growth (H : Fin m → A) (f : Fin d → Fin m)
    (i : Fin m) {K : ℝ} (hK : IsCommutatorGrowthBound H K) (z : ℂ)
    (hz : (d * ‖z‖) * (2 * K) ≤ 1 / 2) :
    let Z := fun j ↦ z • H (f j)
    ‖multiConj Z (H i) 1 - (H i + ⁅∑ j, Z j, H i⁆)‖ ≤
      2 * (d * ‖z‖) ^ 2 * pairCommutatorNormSum H * (2 * K) := by
  let Z := fun j ↦ z • H (f j)
  let c := (d * ‖z‖) ^ 2 * pairCommutatorNormSum H * (2 * K)
  let E := Real.exp (2 * ∑ j, ‖Z j‖)
  have hc : 0 ≤ c := by dsimp [c]; positivity [hK.1, pairCommutatorNormSum_nonneg H]
  have hα n : αCommConj Z (H i) (2 + n) / (2 + n).factorial ≤ c * (1 / 2 : ℝ) ^ n := by
    apply (alpha_scaled_le H f i hK z (show 1 ≤ 2 + n by lia)).trans
    calc
      _ = c * ((d * ‖z‖) * (2 * K)) ^ n := by
        rw [show 2 + n - 1 = 1 + n by lia]
        simp only [c, pow_add, pow_one, mul_pow]; ring
      _ ≤ _ := by gcongr; exact mul_nonneg (by positivity) (by linarith [hK.1])
  have hall (N : ℕ) :
      ‖multiConj Z (H i) 1 - (H i + ⁅∑ j, Z j, H i⁆)‖ ≤ 2 * c + c * (1 / 2) ^ N * E := by
    have he := commutatorExpansion_conj Z (H i) (2 + N) 1 (by lia)
    simp only [map_one, one_pow, mul_one, sum_range_add, sum_range_succ, sum_range_zero,
      zero_add, conjCoeff_zero, conjCoeff_one] at he
    have hrem := norm_commutatorRemainder_le Z (H i) (2 + N) 1
    simp only [abs_one, one_pow, mul_one] at hrem
    rw [NormedAlgebra.ext_real (normedAlgebraReal A) (inferInstance : NormedAlgebra ℝ A)] at he
    rw [he, add_assoc, add_sub_cancel_left]
    apply (norm_add_le _ _).trans (add_le_add _ (hrem.trans (mul_le_mul_of_nonneg_right
      (hα N) (Real.exp_pos _).le)))
    calc
      _ ≤ ∑ j ∈ range N, c * (1 / 2 : ℝ) ^ j := (norm_sum_le _ _).trans (sum_le_sum
        fun j _ ↦ (norm_conjCoeff_le_div_factorial Z (H i) _).trans (hα j))
      _ ≤ _ := by rw [← mul_sum, mul_comm 2]; gcongr; exact sum_geometric_two_le _
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul c |>.mul_const E |>.const_add (2 * c)
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hall
  simpa [c, mul_assoc] using hh

end TrotterError
