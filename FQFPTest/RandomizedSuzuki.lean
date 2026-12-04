/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.RandomizedSuzuki

/-!
# Randomized Suzuki error constants
-/

open Qudit TrotterError

variable {H : Qudit} {L : ℕ}

example (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (t Λ : ℝ) (hΛ : 0 ≤ Λ) (hbound : ∀ i, ‖A i‖ ≤ Λ) :
    let z := 2 * (Λ * |t|)
    let y := z * (L : ℝ)
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedSuzukiStep 1 A hA t).toSuperoperator) : Superoperator H H).diamondNorm ≤
      4 * y ^ 6 / 36 * Real.exp (2 * y) + 2 * z ^ 3 * (L : ℝ) ^ 2 * Real.exp y := by
  have h := diamondNorm_randomizedSuzuki_le (1 : ℕ+) A hA t Λ hΛ hbound
    (r := 1) (by decide)
  have hstage : suzukiStages (1 : ℕ+) = 2 := rfl
  change _ ≤ _
  norm_num [randomizedSuzukiErrorBound, hstage, Nat.factorial] at h ⊢
  exact h

example (A : Fin L → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (t : ℝ) (σ : Equiv.Perm (Fin L)) :
    (permutedSuzukiEvolution 1 A hA t σ).val = (suzuki2Data L).eval (A ∘ σ) t :=
  rfl

#print axioms FQFP.norm_tsum_complex_exp_tail_le
#print axioms norm_suzukiMeanTerm_sub_le
#print axioms norm_suzukiOperatorMean_sub_exp_le
#print axioms diamondNorm_randomizedSuzuki_hamiltonian_le
