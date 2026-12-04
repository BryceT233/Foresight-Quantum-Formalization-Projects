/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.CQM.Qudit.Channel.QDrift
import FQFP.CQM.Qudit.State.Pure.Qubit

/-!
# qDRIFT sampling and ordered path semantics
-/

open Qudit Qudit.QuantumChannel
open scoped BigOperators

noncomputable section

variable {H : Qudit}

private def strengths : Fin 2 → ℝ := ![1, 3]

private lemma strengths_nonneg (i) : 0 ≤ strengths i := by
  fin_cases i <;> norm_num [strengths]

private lemma strengths_sum : ∑ i, strengths i = 4 := by
  norm_num [Fin.sum_univ_two, strengths]

example (K : Fin 2 → selfAdjoint (Operator H)) (t : ℝ) (N : ℕ+) :
    (qDriftStep K strengths strengths_nonneg (by rw [strengths_sum]; norm_num)
      (t / N)).toSuperoperator =
      (1 / 4 : ℂ) • (ofUnitary (hamiltonianRotation (K 0) (4 * t / N))).toSuperoperator +
      (3 / 4 : ℂ) • (ofUnitary (hamiltonianRotation (K 1) (4 * t / N))).toSuperoperator := by
  rw [toSuperoperator_qDriftStep, strengths_sum, Fin.sum_univ_two]
  norm_num [strengths, mul_div_assoc]

example (U : Fin 2 → unitary (Operator H)) (hne : U 1 * U 0 ≠ U 0 * U 1) :
    let ω : Fin 2 → Fin 2 := ![0, 1]
    (∏ k, strengths (ω k) / ∑ j, strengths j) = 3 / 16 ∧
      unitaryPath U ω = U 1 * U 0 ∧ unitaryPath U ω ≠ U 0 * U 1 := by
  norm_num [unitaryPath, List.ofFn_succ, Fin.prod_univ_two, strengths_sum, strengths, hne]

private def qubitUnitary (V : CategoryTheory.End Qubit)
    [CategoryTheory.DaggerCategory.IsUnitary V.asHom] : unitary (Operator Qubit) :=
  let e : CategoryTheory.End Qubit ≃⋆ₐ[ℂ] Operator Qubit :=
    .ofAlgEquiv (endAlgEquiv Qubit) endAlgEquiv_star
  ⟨e V, Unitary.map_mem e ((CategoryTheory.End.mem_unitary_iff V).mpr inferInstance)⟩

-- Executing X and then Z gives the negative of the opposite operator product.
example :
    (unitaryPath ![qubitUnitary Qubit.pauliX, qubitUnitary Qubit.pauliZ]
      (![0, 1] : Fin 2 → Fin 2)).val = -endAlgEquiv Qubit (Qubit.pauliX * Qubit.pauliZ) := by
  change endAlgEquiv Qubit (Qubit.pauliZ * Qubit.pauliX) = _
  rw [Qubit.pauliZ_mul_pauliX, map_neg]

example (U : Fin 2 → unitary (Operator H)) :
    let ω : Fin 2 → Fin 2 := ![0, 0]
    (∏ k, strengths (ω k) / ∑ j, strengths j) = 1 / 16 ∧
      unitaryPath U ω = U 0 * U 0 := by
  norm_num [unitaryPath, List.ofFn_succ, Fin.prod_univ_two, strengths_sum, strengths]

example (U : Fin 2 → unitary (Operator H)) (ω : Fin 0 → Fin 2) :
    (∏ k, strengths (ω k) / ∑ j, strengths j) = 1 ∧ unitaryPath U ω = 1 := by
  simp [unitaryPath]

example (K : Fin 2 → selfAdjoint (Operator H)) (s : ℝ) :
    qDriftStep K ![0, 3] (by intro i; fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) s = ofUnitary (hamiltonianRotation (K 1) (3 * s)) := by
  apply qDriftStep_eq_ofUnitary_of_single (j := 1)
  intro i hi
  fin_cases i <;> simp_all

-- Adjoining an arbitrary term with zero strength preserves both the weights and the duration.
example {ι : Type*} [Fintype ι] (K : ι → selfAdjoint (Operator H))
    (extra : selfAdjoint (Operator H)) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hpos : 0 < ∑ i, h i) (s : ℝ) :
    qDriftStep (fun o : Option ι => o.elim extra K) (fun o => o.elim 0 h)
      (by rintro (_ | i); exact le_rfl; exact hh i) (by simpa [Fintype.sum_option]) s =
      qDriftStep K h hh hpos s := by
  apply QuantumChannel.ext
  simp [toSuperoperator_qDriftStep, Fintype.sum_option]

#print axioms toSuperoperator_qDriftStep_pow
#print axioms qDriftStep_eq_ofUnitary_of_single
