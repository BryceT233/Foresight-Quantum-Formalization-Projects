/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ExponentialTail
public import FQFP.Analysis.Normed.Algebra.ExponentialListBounds
public import FQFP.Analysis.Normed.Algebra.ProductFormula.RepeatedWordBounds
public import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.Order

/-!
# Operator-norm errors for permutation-averaged Suzuki formulas

The order certificate removes all degrees through `2 * k`. For the average,
the remaining error is supported on words with repeated labels. The resulting
coefficient bound and its factorial tail are the operator estimates used by
Childs, Ostrander and Su (Quantum 3, 182, 2019).
-/

@[expose] public noncomputable section

open Finset NormedSpace FQFP FQFP.WordCoefficient

namespace TrotterError

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {Υ Γ : ℕ}

/-- The operator mean of the Suzuki formulas obtained by relabeling all stages together. -/
def suzukiOperatorMean (k : ℕ+) (H : Fin Γ → A) (t : ℝ) : A :=
  (Γ.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin Γ), (suzukiData k Γ).eval (H ∘ σ) t

variable [NormedAlgebra ℚ A]

/-- The degree-`s` term of the exponential of the sum of the generators. -/
def exactSumExpTerm (H : Fin Γ → A) (s : ℕ) : A :=
  (s.factorial : ℚ)⁻¹ • (∑ j, H j) ^ s

/-- The degree-`s` coefficient of the operator mean. -/
def suzukiMeanTerm (k : ℕ+) (H : Fin Γ → A) (s : ℕ) : A :=
  (Γ.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin Γ),
    expListTerm ((suzukiData k Γ).generatorList (H ∘ σ)) s

/-- At every order the Suzuki stage count is at least one. -/
lemma one_le_suzukiStages (k : ℕ+) : (1 : ℝ) ≤ suzukiStages k := by
  rw [Nat.one_le_cast, suzukiStages]
  exact Nat.mul_pos (by decide) (by positivity)

omit [NormedAlgebra ℚ A] in
private lemma norm_sum_generators_le (P : ProductFormulaData Υ Γ) (hP : P.CoeffAbsLeOne)
    (H : Fin Γ → A) {b : ℝ} (hH : ∀ j, ‖H j‖ ≤ b) :
    ((P.generatorList H).map norm).sum ≤ (Υ : ℝ) * b * Γ := by
  rw [ProductFormulaData.generatorList_eq_map, List.map_map, sum_evalIndexList]
  calc
    _ ≤ ∑ _ : Fin Υ × Fin Γ, b :=
      sum_le_sum fun i _ => (P.norm_generator_le hP H i).trans (hH _)
    _ = _ := by simp [Nat.cast_mul, mul_right_comm]

variable [NormOneClass A]

omit [NormedAlgebra ℝ A] in
private lemma norm_exactSumExpTerm_le (k : ℕ+) (H : Fin Γ → A) (s : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hH : ∀ j, ‖H j‖ ≤ b) :
    ‖exactSumExpTerm H s‖ ≤ ((suzukiStages k : ℝ) * b * Γ) ^ s / s.factorial := by
  have hsum : ‖∑ j, H j‖ ≤ (suzukiStages k : ℝ) * b * Γ := calc
    _ ≤ ∑ _ : Fin Γ, b := (norm_sum_le _ _).trans (sum_le_sum fun j _ => hH j)
    _ = b * Γ := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hb (one_le_suzukiStages k)) (Nat.cast_nonneg _)
  exact (norm_exp_term_le (∑ j, H j) s).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsum s) (by positivity))

/-- One Suzuki branch has the full factorial coefficient bound in every degree. -/
lemma norm_suzukiTerm_sub_le (k : ℕ+) (H : Fin Γ → A) (s : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hH : ∀ j, ‖H j‖ ≤ b) :
    ‖expListTerm ((suzukiData k Γ).generatorList H) s - exactSumExpTerm H s‖ ≤
      2 * (((suzukiStages k : ℝ) * b * Γ) ^ s / s.factorial) := by
  have hl := norm_sum_generators_le _ (suzukiData_coeffAbsLeOne k Γ) H hH
  have hterm := (norm_expListTerm_le ((suzukiData k Γ).generatorList H) s).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (list_sum_norm_nonneg _) hl s) (by positivity))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hterm (norm_exactSumExpTerm_le k H s hb hH))

omit [NormOneClass A] in
/-- The low-degree coefficients of the mean agree exactly with those of the target exponential. -/
lemma suzukiMeanTerm_eq_exactSumExpTerm (k : ℕ+) (H : Fin Γ → A) (s : ℕ)
    (hs : s ≤ 2 * (k : ℕ)) :
    suzukiMeanTerm k H s = exactSumExpTerm H s := by
  have h (σ : Equiv.Perm (Fin Γ)) :
      expListTerm ((suzukiData k Γ).generatorList (H ∘ σ)) s = exactSumExpTerm H s := by
    rw [expListTerm_suzukiData k (H ∘ σ) s hs, exactSumExpTerm]
    simp only [Function.comp_apply, Equiv.sum_comp σ H]
  simp only [suzukiMeanTerm, h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity : (Γ.factorial : ℝ) ≠ 0),
    one_smul]

private lemma factorial_collision_factor (s : ℕ) (hs : 2 ≤ s) :
    2 * (s.choose 2 : ℝ) / s.factorial = (Nat.factorial (s - 2) : ℝ)⁻¹ := by
  rw [Nat.cast_choose ℝ hs]
  norm_num [Nat.factorial]
  field_simp

variable [IsScalarTower ℚ ℝ A]

/-- Only repeated words contribute to the mean coefficient error. Their bound retains
one fewer power of the number of generators in every degree `s ≥ 2`. -/
theorem norm_suzukiMeanTerm_sub_le (k : ℕ+) (H : Fin Γ → A) (s : ℕ) (hs : 2 ≤ s)
    {b : ℝ} (hb : 0 ≤ b) (hH : ∀ j, ‖H j‖ ≤ b) :
    ‖suzukiMeanTerm k H s - exactSumExpTerm H s‖ ≤
      ((suzukiStages k : ℝ) * b) ^ s * (Γ : ℝ) ^ (s - 1) / (s - 2).factorial := by
  let P := suzukiData k Γ
  let u := permutationAverage (P.wordTerm s)
  let v : MonoidAlgebra ℝ (FreeMonoid (Fin Γ)) := uniformTerm 1 s
  let z := (suzukiStages k : ℝ) * b
  let D : ℝ := ((Γ ^ s - Γ.descFactorial s : ℕ) : ℝ)
  have hz : 0 ≤ z := by positivity
  have hD : 0 ≤ D := by positivity
  have hcoeff (w : FreeMonoid (Fin Γ)) (hw : w.toList.Nodup) : (u - v).coeff w = 0 := by
    change u.coeff w - v.coeff w = 0
    rw [coeff_permutationAverage_suzukiData_of_nodup k s w hw, sub_self]
  have heval := eval_eq_repeatedEval_of_nodup_coeff_eq_zero H (u - v) hcoeff
  have hscalar : (s.factorial : ℝ)⁻¹ • (∑ j, H j) ^ s = exactSumExpTerm H s := by
    rw [exactSumExpTerm, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  rw [map_sub, map_sub, show u = permutationAverage (P.wordTerm s) from rfl,
    P.eval_permutationAverage_wordTerm, show v = uniformTerm 1 s from rfl, eval_uniformTerm,
    one_pow, one_div, hscalar] at heval
  simp only [← ProductFormulaData.generatorList_eq_map] at heval
  change suzukiMeanTerm k H s - exactSumExpTerm H s =
    repeatedEval H u - repeatedEval H v at heval
  have hu : ‖repeatedEval H u‖ ≤ z ^ s / s.factorial * D :=
    P.norm_repeatedEval_permutationAverage_wordTerm_le (suzukiData_coeffAbsLeOne k Γ) H hb hH s
  have hv : ‖repeatedEval H v‖ ≤ z ^ s / s.factorial * D := calc
    _ ≤ b ^ s / s.factorial * D := by
      simpa only [Fintype.card_fin] using norm_repeatedEval_uniformTerm_le H hb hH s
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hb (le_mul_of_one_le_left hb (one_le_suzukiStages k)) _) (by positivity)) hD
  have hcount : D ≤ (s.choose 2 : ℝ) * (Γ : ℝ) ^ (s - 1) := by
    have hc := card_repeatedWords_le (Fin Γ) s
    simp only [card_repeatedWords, Fintype.card_fin] at hc
    dsimp [D]
    exact_mod_cast hc
  calc
    _ ≤ 2 * (z ^ s / s.factorial * D) := by
      rw [heval, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hu hv)
    _ ≤ 2 * (z ^ s / s.factorial * ((s.choose 2 : ℝ) * (Γ : ℝ) ^ (s - 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount (by positivity)) (by norm_num)
    _ = _ := by
      calc
        _ = z ^ s * (Γ : ℝ) ^ (s - 1) * (2 * (s.choose 2 : ℝ) / s.factorial) := by ring
        _ = _ := by rw [factorial_collision_factor s hs, div_eq_mul_inv]

variable [CompleteSpace A]

omit [NormedAlgebra ℚ A] [NormOneClass A] [IsScalarTower ℚ ℝ A] [CompleteSpace A] in
private lemma eval_smul_generators_one (P : ProductFormulaData Υ Γ)
    (H : Fin Γ → A) (t : ℝ) :
    P.eval (fun j => t • H j) 1 = P.eval H t := by
  simp only [ProductFormulaData.eval, ProductFormulaData.evalFactor, ProductFormulaData.generator,
    one_smul]
  simp_rw [smul_comm t]

omit [NormOneClass A] [IsScalarTower ℚ ℝ A] in
private lemma hasSum_suzukiMeanTerm (k : ℕ+) (H : Fin Γ → A) :
    HasSum (suzukiMeanTerm k H) (suzukiOperatorMean k H 1) := by
  unfold suzukiMeanTerm suzukiOperatorMean
  apply HasSum.const_smul
  apply hasSum_sum
  intro σ _
  simpa only [ProductFormulaData.eval_eq_expListProduct_generatorList, expListProduct,
    one_smul] using
    hasSum_expListTerm ((suzukiData k Γ).generatorList (H ∘ σ))

omit [IsScalarTower ℚ ℝ A] in
/-- One Suzuki branch has the exponential factorial tail at the single-step scale. -/
theorem norm_suzuki_eval_sub_exp_le (k : ℕ+) (H : Fin Γ → A) (t : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hH : ∀ j, ‖H j‖ ≤ b) :
    let y := (suzukiStages k : ℝ) * (b * |t|) * Γ
    ‖(suzukiData k Γ).eval H t - exp (t • ∑ j, H j)‖ ≤
      2 * (y ^ (2 * (k : ℕ) + 1) / (2 * (k : ℕ) + 1).factorial * Real.exp y) := by
  let B : Fin Γ → A := fun j => t • H j
  let d := 2 * (k : ℕ) + 1
  let l := (suzukiData k Γ).generatorList B
  let y := (suzukiStages k : ℝ) * (b * |t|) * Γ
  have hB (j : Fin Γ) : ‖B j‖ ≤ b * |t| := by
    simpa only [B, norm_smul, Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left (hH j) (abs_nonneg t)
  have h := (hasSum_expListTerm l).sub
    (exp_series_hasSum_exp' (𝕂 := ℚ) (∑ j, B j))
  have heval : (l.map exp).prod = (suzukiData k Γ).eval H t := by
    rw [← eval_smul_generators_one _ H t, ProductFormulaData.eval_eq_expListProduct_generatorList]
    simp only [expListProduct, one_smul, l, B]
  change HasSum (fun i => expListTerm l i - exactSumExpTerm B i)
    ((l.map exp).prod - exp (∑ j, B j)) at h
  have hsum : (∑ j, B j) = t • ∑ j, H j := (smul_sum ..).symm
  rw [heval, hsum] at h
  exact norm_hasSum_le_factorial_tail h d d (by norm_num) (by positivity : 0 ≤ y)
    (fun i hi => sub_eq_zero.mpr (expListTerm_suzukiData k B i (by dsimp [d] at hi; lia)))
    (fun j => norm_suzukiTerm_sub_le k B (j + d) (mul_nonneg hb (abs_nonneg _)) hB)

/-- The operator mean has the collision-improved exponential tail at the single-step scale. -/
theorem norm_suzukiOperatorMean_sub_exp_le (k : ℕ+) (H : Fin Γ → A) (t : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hH : ∀ j, ‖H j‖ ≤ b) :
    let z := (suzukiStages k : ℝ) * (b * |t|)
    let y := z * Γ
    ‖suzukiOperatorMean k H t - exp (t • ∑ j, H j)‖ ≤
      z ^ (2 * (k : ℕ) + 1) * (Γ : ℝ) ^ (2 * (k : ℕ)) /
        (2 * (k : ℕ) - 1).factorial * Real.exp y := by
  let B : Fin Γ → A := fun j => t • H j
  let d := 2 * (k : ℕ) + 1
  let e := 2 * (k : ℕ) - 1
  let z := (suzukiStages k : ℝ) * (b * |t|)
  let y := z * Γ
  have hk := k.pos
  have hd : d = e + 2 := by dsimp [d, e]; lia
  have he : 2 * (k : ℕ) = e + 1 := by dsimp [e]; lia
  have hB (j : Fin Γ) : ‖B j‖ ≤ b * |t| := by
    simpa only [B, norm_smul, Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left (hH j) (abs_nonneg t)
  have h := (hasSum_suzukiMeanTerm k B).sub
    (exp_series_hasSum_exp' (𝕂 := ℚ) (∑ j, B j))
  have hmean : suzukiOperatorMean k B 1 = suzukiOperatorMean k H t := by
    unfold suzukiOperatorMean
    simp_rw [show ∀ σ : Equiv.Perm (Fin Γ), B ∘ σ = (fun j => t • (H ∘ σ) j) from fun _ => rfl,
      eval_smul_generators_one]
  change HasSum (fun i => suzukiMeanTerm k B i - exactSumExpTerm B i)
    (suzukiOperatorMean k B 1 - exp (∑ j, B j)) at h
  have hsum : (∑ j, B j) = t • ∑ j, H j := (smul_sum ..).symm
  rw [hmean, hsum] at h
  have htail := norm_hasSum_le_factorial_tail h d e
    (show 0 ≤ z ^ 2 * Γ by positivity) (show 0 ≤ y by positivity)
    (fun i hi => sub_eq_zero.mpr
      (suzukiMeanTerm_eq_exactSumExpTerm k B i (by dsimp [d] at hi; lia))) (fun j => by
    have hn := norm_suzukiMeanTerm_sub_le k B (j + d) (by lia) (mul_nonneg hb (abs_nonneg _)) hB
    refine hn.trans_eq ?_
    change z ^ (j + d) * (Γ : ℝ) ^ (j + d - 1) / (j + d - 2).factorial =
      z ^ 2 * Γ * (y ^ (j + e) / (j + e).factorial)
    rw [show j + d - 2 = j + e by lia, show j + d - 1 = j + e + 1 by lia,
      show j + d = j + e + 2 by lia, pow_add z, pow_succ, show y = z * Γ from rfl, mul_pow]
    ring)
  refine htail.trans_eq ?_
  change z ^ 2 * Γ * (y ^ e / e.factorial * Real.exp y) =
    z ^ d * (Γ : ℝ) ^ (2 * (k : ℕ)) / e.factorial * Real.exp y
  rw [hd, he, pow_add z, pow_succ, show y = z * Γ from rfl, mul_pow]
  ring

end TrotterError
