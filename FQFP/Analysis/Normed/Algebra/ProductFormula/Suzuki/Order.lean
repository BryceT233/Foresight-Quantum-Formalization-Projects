/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Analysis.Normed.Algebra.ProductFormula.LowOrder
public import FQFP.RingTheory.PowerSeries.Noncommutative.CompositionOrder

/-!
# Order of the Suzuki recursion

The recursively defined staged formula has the same exponential-list coefficients
as the exact sum through degree `2 * k`. The proof uses the actual multiplication
order of the staged data and works for any finite generator family.
-/

@[expose] public noncomputable section

open FQFP NormedSpace
open scoped RealScalar

namespace TrotterError

/-- In the step from half-order `k` to `k + 1` the leading odd power sum vanishes. -/
lemma suzukiU_odd_power_sum (k : ℕ+) :
    4 * suzukiU ((k : ℕ) + 1) ^ (2 * (k : ℕ) + 1) +
      (1 - 4 * suzukiU ((k : ℕ) + 1)) ^ (2 * (k : ℕ) + 1) = 0 := by
  let d : ℕ := 2 * (k : ℕ) + 1
  let z := (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let p := suzukiU ((k : ℕ) + 1)
  have hd : (d : ℝ) ≠ 0 := by dsimp [d]; positivity
  have hexp : 2 * (((k : ℕ) + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by
    dsimp [d]
    push_cast
    ring
  have hz : z ^ d = 4 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
    rw [one_div, inv_mul_cancel₀ hd, Real.rpow_one]
  have hk : 2 ≤ (k : ℕ) + 1 := by have := k.pos; lia
  have hdenom : 0 < 4 - z := by
    simpa only [hexp] using suzukiU_denom_pos ((k : ℕ) + 1) hk
  have hp : p = 1 / (4 - z) := by rw [show p = suzukiU ((k : ℕ) + 1) from rfl, suzukiU, hexp]
  have hcenter : 1 - 4 * p = -(z * p) := by
    rw [hp]
    field_simp [hdenom.ne']
    ring
  have hodd : Odd d := ⟨k, rfl⟩
  change 4 * p ^ d + (1 - 4 * p) ^ d = 0
  rw [hcenter, hodd.neg_pow, mul_pow, hz, add_neg_cancel]

private def suzukiStepWeights (k : ℕ+) : List ℝ :=
  let p := suzukiU ((k : ℕ) + 1)
  [p, p, 1 - 4 * p, p, p]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {Γ : ℕ}

private lemma suzuki2Data_generatorList (H : Fin Γ → A) :
    (suzuki2Data Γ).generatorList H =
      let half := (List.finRange Γ).map (fun i => (1 / 2 : ℝ) • H i)
      half ++ half.reverse := by
  simp only [ProductFormulaData.generatorList_eq_map, suzuki2Data_evalIndexList,
    List.map_append, List.map_map]
  rw [← List.map_reverse]
  congr 1
  · have hfac (γ : Fin Γ) :
        (suzuki2Data Γ).generator H (1, γ) = (1 / 2 : ℝ) • H (Fin.revPerm γ) := by
      simp [ProductFormulaData.generator]
    simp only [Function.comp_def, hfac]
    simpa only [Function.comp_def] using
      TrotterError.List.finRange_reverse_map_comp_revPerm (fun i : Fin Γ => (1 / 2 : ℝ) • H i)

private lemma suzukiData_succ_generatorList (k : ℕ+) (H : Fin Γ → A) :
    (suzukiData (k + 1) Γ).generatorList H =
      (suzukiStepWeights k).flatMap (fun c => ((suzukiData k Γ).generatorList H).map (c • ·)) := by
  rw [suzukiData_add_one, ProductFormulaData.suzukiStep,
    ProductFormulaData.castStages_generatorList]
  simp only [ProductFormulaData.concat_generatorList, ProductFormulaData.scale_generatorList,
    suzukiStepWeights, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The Suzuki schedule's list of generators is a palindrome at every half-order. -/
lemma suzukiData_generatorList_reverse (k : ℕ+) (H : Fin Γ → A) :
    ((suzukiData k Γ).generatorList H).reverse = (suzukiData k Γ).generatorList H := by
  induction k with
  | one =>
    change ((suzuki2Data Γ).generatorList H).reverse = (suzuki2Data Γ).generatorList H
    rw [suzuki2Data_generatorList]
    simp
  | succ k ih =>
    rw [suzukiData_succ_generatorList, List.reverse_flatMap]
    simp [suzukiStepWeights, Function.comp_def, ← List.map_reverse, ih]

/-- Through degree `2 * k`, Suzuki's ordered coefficients equal those of the exact sum. -/
theorem expListTerm_suzukiData [Algebra ℚ A] (k : ℕ+) (H : Fin Γ → A) :
    ∀ s ≤ 2 * (k : ℕ), expListTerm ((suzukiData k Γ).generatorList H) s =
      (s.factorial : ℚ)⁻¹ • (∑ i, H i) ^ s := by
  induction k with
  | one =>
    let l := (suzuki2Data Γ).generatorList H
    have hsum : l.sum = ∑ i, H i := by
      rw [show l = (suzuki2Data Γ).generatorList H from rfl, suzuki2Data_generatorList]
      simp only [List.sum_append, List.sum_reverse, List.finRange, List.map_ofFn,
        Function.comp_def, List.sum_ofFn, ← Finset.smul_sum, ← add_smul]
      norm_num
    have hpal : l.reverse = l := suzukiData_generatorList_reverse 1 H
    intro s hs
    change s ≤ 2 at hs
    change expListTerm l s = _
    interval_cases s <;> simp [expListTerm_two_of_reverse_eq l hpal, hsum, Nat.factorial]
  | succ k ih =>
    intro s hs
    change s ≤ 2 * ((k : ℕ) + 1) at hs
    rw [suzukiData_succ_generatorList]
    apply expListTerm_flatMap_scale_eq_of_odd _ _ _ (d := 2 * (k : ℕ) + 1)
    · exact ⟨k, rfl⟩
    · exact suzukiData_generatorList_reverse k H
    · simp [suzukiStepWeights]
    · simp [suzukiStepWeights]; ring
    · simp only [suzukiStepWeights, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      linear_combination suzukiU_odd_power_sum k
    · intro i hi
      exact ih i (by lia)
    · lia

/-- The staged Suzuki formula has order `2 * k` in the native approximation interface. -/
theorem isOrderOf_suzukiData [CompleteSpace A] (k : ℕ+) (H : Fin Γ → A) :
    (suzukiData k Γ).IsOrderOf (2 * (k : ℕ)) H := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact isOrderOf_of_expListTerm H ((suzukiData k Γ).generatorList H) _
    (fun t => (suzukiData k Γ).eval_eq_expListProduct_generatorList H t)
    (expListTerm_suzukiData k H)

end TrotterError
