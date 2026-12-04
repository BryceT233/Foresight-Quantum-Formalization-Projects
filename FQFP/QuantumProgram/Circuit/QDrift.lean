/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.QDriftCost
public import FQFP.QuantumProgram.Circuit.Trotter

/-!
# qDRIFT compilation to native Hamiltonian gates

The compiler reads one label per gate in chronological order. Averaging the channels of those
programs gives the precision-certified channel, including when the selected program is empty.
-/

@[expose] public section

namespace QuantumProgram

open Qudit Qudit.QuantumChannel

noncomputable section

variable {H : Qudit} {ι : Type*} [Fintype ι]
variable (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)

/-- Native exponential gates in execution order for a sampled path covering time `t`. -/
def qDriftGates (t : ℝ) {n : ℕ} (ω : Fin n → ι) : List (UnitaryProgram H) :=
  List.ofFn fun k => hamiltonianGate (K (ω k)) ((∑ j, h j) * (t / n))

/-- Each draw contributes exactly one native gate, including repeated labels. -/
lemma length_qDriftGates (t : ℝ) {n : ℕ} (ω : Fin n → ι) :
    (qDriftGates K h t ω).length = n := List.length_ofFn

/-- Executing the generated gate list implements the sampled path unitary. -/
lemma toOperator_sequence_qDriftGates (t : ℝ) {n : ℕ} (ω : Fin n → ι) :
    (UnitaryProgram.sequence (qDriftGates K h t ω)).toOperator =
      (qDriftPathUnitary K h t ω).val := by
  simp only [UnitaryProgram.toOperator_sequence, qDriftGates, qDriftPathUnitary, unitaryPath,
    SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def,
    toOperator_hamiltonianGate]

/-- The compiler's channel is the probability-weighted mixture of the actual program denotations. -/
lemma toSuperoperator_qDriftAverage_eq_sum_programs (hh : ∀ i, 0 ≤ h i) (t ε : ℝ) :
    (qDriftAverage K h hh t ε).toSuperoperator =
      ∑ ω : Fin (qDriftSteps (∑ i, h i) t ε) → ι, (qDriftPathWeight h ω : ℂ) •
        (UnitaryProgram.sequence (qDriftGates K h t ω)).toChannel.toSuperoperator := by
  rw [toSuperoperator_qDriftAverage]
  apply Finset.sum_congr rfl
  intro ω _
  exact congrArg ((qDriftPathWeight h ω : ℂ) • ·)
    (congrArg Superoperator.conjugate (toOperator_sequence_qDriftGates K h t ω).symm)

/-- qDRIFT compilation at positive tolerance: averaged half-diamond error, rounded count,
and exact length and operator semantics of every sampled program. -/
theorem qDrift_precision_and_cost (hh : ∀ i, 0 ≤ h i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let n := qDriftSteps (∑ i, h i) t ε
    let Φ := (qDriftAverage K h hh t ε).toSuperoperator
    (Φ - (ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)).toSuperoperator).diamondNorm / 2 ≤ ε ∧
      (n : ℝ) ≤ 2 * ((∑ i, h i) * t) ^ 2 / ε + 1 ∧
      Φ = ∑ ω : Fin n → ι, (qDriftPathWeight h ω : ℂ) •
        (UnitaryProgram.sequence (qDriftGates K h t ω)).toChannel.toSuperoperator ∧
      ∀ ω : Fin n → ι, (qDriftGates K h t ω).length = n ∧
        (UnitaryProgram.sequence (qDriftGates K h t ω)).toOperator =
          (qDriftPathUnitary K h t ω).val :=
  ⟨half_diamondNorm_qDriftAverage_sub_le K h hh hK t hε, qDriftSteps_le hε,
    toSuperoperator_qDriftAverage_eq_sum_programs K h hh t ε,
    fun ω => ⟨length_qDriftGates K h t ω, toOperator_sequence_qDriftGates K h t ω⟩⟩

end

end QuantumProgram
