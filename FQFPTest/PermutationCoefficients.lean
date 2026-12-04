/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.RepeatedWordBounds

/-!
# Distinct and repeated labels in randomized product formulas
-/

open FQFP FQFP.WordCoefficient TrotterError

noncomputable section

private def weights (i : Fin 2) : ℝ := if i = 0 then 1 else -(1 / 2)

private def signedStages : ProductFormulaData 2 3 where
  coeff := fun i => weights i.1
  perm := fun i => if i = 0 then Equiv.refl _ else Fin.revPerm

example (w : Fin 2 → Fin 3) (hw : Function.Injective w) :
    (permutationAverage (signedStages.wordTerm 2)).coeff (FreeMonoid.ofList (List.ofFn w)) =
      1 / 8 := by
  rw [signedStages.coeff_permutationAverage_wordTerm weights (fun _ => rfl) w hw]
  norm_num [Fin.sum_univ_two, weights]

example : (repeatedWords (Fin 3) 2).card = 3 := by
  rw [card_repeatedWords]
  norm_num [Nat.descFactorial]

example : (repeatedWords (Fin 3) 4).card = 81 := by
  rw [card_repeatedWords]
  norm_num [Nat.descFactorial]

example : (repeatedWords (Fin 3) 0).card = 0 := by
  simp [card_repeatedWords]

example {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B]
    (H : Fin 3 → B) {b : ℝ} (hb : 0 ≤ b) (hH : ∀ i, ‖H i‖ ≤ b) :
    ‖repeatedEval H (permutationAverage (signedStages.wordTerm 4))‖ ≤ (2 * b) ^ 4 / 24 * 81 := by
  have hw : ∀ i, |weights i| ≤ 1 := by
    rw [Fin.forall_fin_two]
    norm_num [weights]
  have hp : signedStages.CoeffAbsLeOne := fun i => hw i.1
  simpa [Nat.descFactorial, Nat.factorial] using
    signedStages.norm_repeatedEval_permutationAverage_wordTerm_le hp H hb hH 4

#print axioms ProductFormulaData.coeff_permutationAverage_wordTerm
#print axioms coeff_permutationAverage_suzukiData
#print axioms ProductFormulaData.norm_repeatedEval_permutationAverage_wordTerm_le
#print axioms card_repeatedWords_le
