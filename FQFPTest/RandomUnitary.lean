/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Error.RandomUnitary
import FQFP.CQM.Qudit.Error.ProductFormula
import FQFP.CQM.Qudit.Error.RandomizedLieTrotter
import FQFP.RingTheory.PowerSeries.Noncommutative.ExponentialListLowDegree

/-!
# Random unitary mixing and repeated evolution
-/

open CategoryTheory MonoidalCategory Qudit
open NormedSpace
open scoped BigOperators

noncomputable section

variable {H : Qudit}

example (V : unitary (Operator H)) (p : Fin 1 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (r : ℕ) :
    (((QuantumChannel.randomUnitary p hp hs (fun _ => V)).toSuperoperator ^ r -
      (QuantumChannel.ofUnitary V).toSuperoperator ^ r) : Superoperator H H).diamondNorm = 0 := by
  apply le_antisymm ?_ (Superoperator.diamondNorm_nonneg _)
  have h := QuantumChannel.diamondNorm_randomUnitary_pow_sub_pow_le p hp hs (fun _ => V) V
    (a := 0) (b := 0) (by simp) (by
      have h := Fin.sum_univ_one p
      rw [h] at hs
      simp [hs]) r
  simpa using h

example (A : Fin 2 → Operator H) (hA : ∀ i, star (A i) = -(A i))
    (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (U : Fin 2 → unitary (Operator H)) (t : ℝ) {r : ℕ} (hr : 0 < r)
    (a b : ℝ) (ha : ∀ i, ‖(U i).val - (exactEvolution A hA (t / r)).val‖ ≤ a)
    (hb : ‖(∑ i, (p i : ℂ) • (U i).val) - (exactEvolution A hA (t / r)).val‖ ≤ b) :
    (((QuantumChannel.randomUnitary p hp hs U).toSuperoperator ^ r -
      (QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator) :
        Superoperator H H).diamondNorm ≤ (r : ℝ) * (a ^ 2 + 2 * b) := by
  rw [toSuperoperator_exactEvolution_eq_pow_of_div A hA t hr]
  exact QuantumChannel.diamondNorm_randomUnitary_pow_sub_pow_le p hp hs U _ ha hb r

example (R : Qudit) (X : Operator (H ⊗ R)) (V : unitary (Operator H)) :
    LinearMap.traceNorm ((QuantumChannel.ofUnitary V).toSuperoperator.amplify R X) ≤
      LinearMap.traceNorm X :=
  QuantumChannel.traceNorm_amplify_ofUnitary_le V R X

#print axioms QuantumChannel.toSuperoperator_comp_randomUnitary
#print axioms QuantumChannel.diamondNorm_randomUnitary_sub_le
#print axioms QuantumChannel.diamondNorm_randomUnitary_pow_sub_pow_le
#print axioms toSuperoperator_exactEvolution_eq_pow_of_div

example {A : Type*} [Ring A] [Algebra ℚ A] (a b : A) :
    FQFP.expListTerm [a, b] 2 - FQFP.expListTerm [b, a] 2 = a * b - b * a := by
  simp only [FQFP.expListTerm_cons_two, List.sum_cons, List.sum_nil, add_zero, mul_zero]
  abel

example (A : Fin 2 → Operator H) (hA : ∀ i, star (A i) = -(A i)) (t : ℝ) :
    (lieTrotterBranch A hA t 0).val = exp (t • A 0) * exp (t • A 1) ∧
      (lieTrotterBranch A hA t 1).val = exp (t • A 1) * exp (t • A 0) := by
  rw [lieTrotterBranch_zero_val, lieTrotterBranch_one_val]
  simp [List.finRange_succ]

example {L : ℕ} (h : Fin L → selfAdjoint (Operator H)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hbound : ∀ i, ‖(h i).val‖ ≤ Λ) {r : ℕ} (hr : 0 < r) :
    let A := fun i => hamiltonianGenerator (h i)
    let hA := fun i => star_hamiltonianGenerator (h i)
    (((QuantumChannel.ofUnitary (exactEvolution A hA 0)).toSuperoperator -
      (randomizedLieTrotterStep A hA 0).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm = 0 := by
  dsimp only
  apply le_antisymm ?_ (Superoperator.diamondNorm_nonneg _)
  simpa using diamondNorm_randomizedLieTrotter_hamiltonian_le h 0 Λ hΛ hbound hr

example (A : Fin 1 → Operator H) (hA : ∀ i, star (A i) = -(A i)) (t : ℝ)
    {r : ℕ} (hr : 0 < r) :
    (((QuantumChannel.ofUnitary (exactEvolution A hA t)).toSuperoperator -
      (randomizedLieTrotterStep A hA (t / r)).toSuperoperator ^ r) :
        Superoperator H H).diamondNorm = 0 := by
  have hforward : lieTrotterBranch A hA (t / r) 0 = exactEvolution A hA (t / r) := by
    apply Subtype.ext
    rw [lieTrotterBranch_zero_val]
    simp [exactEvolution, List.finRange_succ]
  have hreverse : lieTrotterBranch A hA (t / r) 1 = exactEvolution A hA (t / r) := by
    apply Subtype.ext
    rw [lieTrotterBranch_one_val]
    simp [exactEvolution, List.finRange_succ]
  rw [toSuperoperator_exactEvolution_eq_pow_of_div A hA t hr,
    toSuperoperator_randomizedLieTrotterStep, hforward, hreverse, ← two_smul ℂ, smul_smul]
  norm_num

#print axioms FQFP.expListTerm_two_add_reverse
#print axioms FQFP.real_exp_sub_sum_le_mul_exp
#print axioms diamondNorm_randomizedLieTrotter_hamiltonian_le
