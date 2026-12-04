/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.SimulationCost

/-!
# Product-formula precision and native exponential counts
-/

open Qudit TrotterError

variable {H : Qudit}

example (L : ℕ) (k : ℕ+) (Λ ε : ℝ) :
    randomizedLieTrotterSlices L 0 Λ ε = 1 ∧
    randomizedSuzukiSlices k L 0 Λ ε = 1 ∧ deterministicSuzukiSlices k L 0 Λ ε = 1 := by
  simp [randomizedLieTrotterSlices, randomizedSuzukiSlices, deterministicSuzukiSlices, sliceCount]

example (A : Fin 3 → Operator H) (hA : ∀ i, star (A i) = -(A i)) (t Λ ε : ℝ)
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let r := randomizedLieTrotterSlices 3 |t| Λ ε
    ((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedLieTrotterStep A hA (t / r)).toSuperoperator ^ r).diamondNorm ≤ ε ∧
    ∀ branch : Fin r → Fin 2, (lieTrotterPath A branch).length = r * 3 :=
  randomizedLieTrotter_precision_and_cost A hA t Λ ε hΛ hε hbound

example (h : Fin 3 → selfAdjoint (Operator H)) (t Λ ε : ℝ)
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hbound : ∀ i, ‖(h i).val‖ ≤ Λ) :
    let k : ℕ+ := 2
    let A := fun i => hamiltonianGenerator (h i)
    let hA := fun i => star_hamiltonianGenerator (h i)
    let r := randomizedSuzukiSlices k 3 |t| Λ ε
    ((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedSuzukiStep k A hA (t / r)).toSuperoperator ^ r).diamondNorm ≤ ε ∧
    ∀ σ : Fin r → Equiv.Perm (Fin 3), (productFormulaPath (suzukiData k 3) A σ).length = r * 30 :=
  randomizedSuzuki_precision_and_cost 2 _ _ t Λ ε hΛ hε (by simpa using hbound)

example (A : Fin 2 → Operator H) (p τ : ℝ) (r : ℕ) (σ : Fin r → Equiv.Perm (Fin 2)) :
    (fiveStageStrangPath A p σ).length = r * 11 ∧
      FQFP.expListProduct (fiveStageStrangPath A p σ) τ =
        (List.ofFn fun i => FQFP.BCH.fiveStageStrangProduct (A (σ i 0)) (A (σ i 1)) p τ).prod :=
  ⟨length_fiveStageStrangPath A p σ, expListProduct_fiveStageStrangPath A p τ σ⟩

example (A : Fin 2 → Operator H) (τ : ℝ) (r : ℕ) (σ : Fin r → Equiv.Perm (Fin 2)) :
    FQFP.expListProduct (fiveStageStrangPath A FQFP.BCH.suzukiP σ) τ =
      FQFP.expListProduct (productFormulaPath (suzukiData 2 2) A σ) τ :=
  expListProduct_fiveStageStrangPath_eq_suzuki A τ σ

#print axioms expListProduct_lieTrotterPath
#print axioms expListProduct_suzukiPath
#print axioms randomizedLieTrotter_precision_and_cost
#print axioms randomizedSuzuki_precision_and_cost
#print axioms deterministicSuzuki_precision_and_cost
#print axioms randomizedLieTrotterSlices_le_rate
#print axioms randomizedSuzukiSlices_le_rate
#print axioms deterministicSuzukiSlices_le_rate
#print axioms lieTrotterPath_length_le_rate
#print axioms randomizedSuzukiPath_length_le_rate
#print axioms deterministicSuzukiPath_length_le_rate
