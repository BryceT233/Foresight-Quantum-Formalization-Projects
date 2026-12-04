/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Analysis.Normed.Algebra.ProductFormula.Suzuki.Order

/-!
# Suzuki order for finite generator families
-/

open FQFP TrotterError

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

example {Γ : ℕ} (H : Fin Γ → A) : (suzuki2Data Γ).IsOrderOf 2 H :=
  isOrderOf_suzukiData 1 H

example (H : Fin 3 → A) : (suzukiData 2 3).IsOrderOf 4 H :=
  isOrderOf_suzukiData 2 H

example [Algebra ℚ A] (a b c : A) :
    expListTerm ((suzukiData 2 3).generatorList ![a, b, c]) 4 =
      ((4 : ℕ).factorial : ℚ)⁻¹ • (a + b + c) ^ 4 := by
  have h := expListTerm_suzukiData (2 : ℕ+) (![a, b, c] : Fin 3 → A) 4 (by decide)
  simpa [Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail, add_assoc] using h

example (k : ℕ+) (H : Fin 3 → A) : (suzukiData k 3).IsOrderOf (2 * (k : ℕ)) H :=
  isOrderOf_suzukiData k H

#print axioms suzukiU_odd_power_sum
#print axioms expListTerm_suzukiData
#print axioms isOrderOf_suzukiData
