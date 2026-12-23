/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.CQM.Qudit.Error.QDriftCost
public import FQFP.QuantumProgram.Circuit.Trotter
public import FQFP.CQM.Qudit.Error.Readout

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
  simp only [UnitaryProgram.toOperator_sequence, qDriftGates, qDriftPathUnitary, coe_unitaryPath,
    List.map_reverse, List.map_ofFn, Function.comp_def, toOperator_hamiltonianGate]

/-- The compiler's channel is the probability-weighted mixture of the actual program denotations. -/
lemma toSuperoperator_qDriftAverage_eq_sum_programs (hh : ∀ i, 0 ≤ h i) (t ε : ℝ) :
    (qDriftAverage K h hh t ε).toSuperoperator =
      ∑ ω : Fin (qDriftSteps (∑ i, h i) t ε) → ι, (qDriftPathWeight h ω : ℂ) •
        (UnitaryProgram.sequence (qDriftGates K h t ω)).toChannel.toSuperoperator := by
  rw [qDriftAverage, toSuperoperator_randomUnitaryOfDistribution]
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

/-- The selected qDRIFT length is minimal for the quadratic budget. The
undivided form includes the empty path at zero strength or zero time. -/
theorem qDriftSteps_le_iff {Λ t ε : ℝ} (hε : 0 < ε) {m : ℕ} :
    qDriftSteps Λ t ε ≤ m ↔ 2 * (Λ * t) ^ 2 ≤ m * ε := by
  rw [qDriftSteps, Nat.ceil_le, div_le_iff₀ hε]

/-- Every path has the certified minimal budget length. A single observed
distribution brackets the error of the mixture, with no pathwise error claim. -/
theorem qDrift_readout_and_length (hh : ∀ i, 0 ≤ h i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (ρ : Density H) {α : Type*} [Fintype α] (M : POVM H α) :
    let n := qDriftSteps (∑ i, h i) t ε
    let Φ := qDriftAverage K h hh t ε
    let Ψ := ofUnitary (hamiltonianRotation (∑ i, h i • K i) t)
    (Φ.toSuperoperator - Ψ.toSuperoperator).diamondNorm / 2 ∈
      Set.Icc ((∑ i, |M.probability (Φ.map ρ) i - M.probability (Ψ.map ρ) i|) / 2) ε ∧
      ∀ (ω : Fin n → ι) (m : ℕ), (qDriftGates K h t ω).length ≤ m ↔
        2 * ((∑ i, h i) * t) ^ 2 ≤ m * ε := by
  intro n Φ Ψ
  refine ⟨⟨Φ.readout_le_half_diamondNorm Ψ ρ M,
    (qDrift_precision_and_cost K h hh hK t hε).1⟩, ?_⟩
  intro ω m
  rw [length_qDriftGates]
  exact qDriftSteps_le_iff hε

/-- With identical normalized generators, even one draw gives the target
exactly. Label probabilities can be arbitrary, including zero weights. -/
theorem qDriftGates_constant (A : selfAdjoint (Operator H)) (hs : ∑ i, h i = 1)
    (t : ℝ) {n : ℕ} (hn : 0 < n) (ω : Fin n → ι) :
    (UnitaryProgram.sequence (qDriftGates (fun _ => A) h t ω)).toOperator =
      (hamiltonianRotation A t).val := by
  rw [toOperator_sequence_qDriftGates, hamiltonianRotation_eq_pow_of_div A t hn]
  simp [qDriftPathUnitary, unitaryPath, hs, List.ofFn_const]

/-- The quadratic certificate cannot lower-bound the necessary path length.
For every proposed limit the compiler can exceed it on an instance where
one gate already has zero error. -/
theorem qDrift_overestimate (A : selfAdjoint (Operator H)) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ N < qDriftSteps 1 1 ε ∧
      (UnitaryProgram.sequence
        (qDriftGates (fun _ : Unit => A) (fun _ => 1) 1 (fun _ : Fin 1 => ()))).toOperator =
          (hamiltonianRotation A 1).val := by
  let ε : ℝ := 1 / (N + 1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε, he, ?_, qDriftGates_constant _ A (by simp) _ (by decide) _⟩
  rw [← not_le, qDriftSteps_le_iff he, not_le]
  unfold ε
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) N]

end

end QuantumProgram
