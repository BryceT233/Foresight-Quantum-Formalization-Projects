/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.ControlledRotation
public import FQFP.QuantumProgram.Circuit.QDrift

/-!
# Controlled qDRIFT programs

The native compiler lifts each Hamiltonian to its control-one block. When sign-flipping
unitaries are supplied, a second compiler emits the four physical instructions for each draw.
Both interpretations use the original strengths, step count and ordered path probabilities.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Qudit Qudit.QuantumChannel Qudit.Qubit

namespace QuantumProgram

noncomputable section

variable {H : Qudit} {ι : Type*} [Fintype ι]
variable (K : ι → selfAdjoint (Operator H)) (h : ι → ℝ)

/-- The lifted unitary on every ordered path is coherent control of that exact target path. -/
theorem qDriftPathUnitary_controlled (t : ℝ) {n : ℕ} (ω : Fin n → ι) :
    (qDriftPathUnitary (controlledHamiltonian H ∘ K) h t ω).val =
      controlledOp (qDriftPathUnitary K h t ω).val := by
  rw [← controlledOpHom_apply]
  simp only [qDriftPathUnitary, coe_unitaryPath, map_list_prod, List.map_reverse, List.map_ofFn,
    Function.comp_def, controlledOpHom_apply,
    hamiltonianRotation_controlledHamiltonian]

/-- At the original step count, native controlled paths have the original precision and length. -/
theorem controlledQDrift_precision_and_cost (hh : ∀ i, 0 ≤ h i) (hK : ∀ i, ‖(K i).val‖ ≤ 1)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let n := qDriftSteps (∑ i, h i) t ε
    let C := controlledHamiltonian H ∘ K
    let U := hamiltonianRotation (∑ i, h i • K i) t
    ((qDriftAverage C h hh t ε).toSuperoperator -
      (ofIsometry (controlled (unitaryHom U))).toSuperoperator).diamondNorm / 2 ≤ ε ∧
      ∀ ω : Fin n → ι, (qDriftGates C h t ω).length = n ∧
        (UnitaryProgram.sequence (qDriftGates C h t ω)).toOperator =
          controlledOp (qDriftPathUnitary K h t ω).val := by
  obtain ⟨herr, _, _, hpath⟩ := qDrift_precision_and_cost (controlledHamiltonian H ∘ K) h hh
    (fun i => (norm_controlledHamiltonian_le (K i)).trans (hK i)) t hε
  refine ⟨?_, fun ω => ⟨(hpath ω).1, (hpath ω).2.trans (qDriftPathUnitary_controlled K h t ω)⟩⟩
  let U := hamiltonianRotation (∑ i, h i • K i) t
  let A := ∑ i, h i • (controlledHamiltonian H) (K i)
  have hideal : (ofUnitary (hamiltonianRotation A t)).toSuperoperator =
      (ofIsometry (controlled (unitaryHom U))).toSuperoperator := by
    apply congrArg Superoperator.conjugate
    change _ = controlledOp (hamiltonianRotation (∑ i, h i • K i) t).val
    dsimp only [A]
    rw [← hamiltonianRotation_controlledHamiltonian, map_sum]
    simp only [map_smul]
  exact hideal ▸ herr

variable (Q : ι → unitary (Operator H))

/-- The expanded chronological program, using the original sample labels and signed step angle. -/
def qDriftHalfAngleGates (t : ℝ) {n : ℕ} (ω : Fin n → ι) : List (ControlledRotationGate H) :=
  (List.ofFn ω).flatMap fun i => ControlledRotationGate.halfAngle (K i) (Q i)
    ((∑ j, h j) * (t / n))

/-- Separate counts of target rotations and controlled auxiliary operations on the emitted list. -/
theorem qDriftHalfAngleGates_counts (t : ℝ) {n : ℕ} (ω : Fin n → ι) :
    let gates := qDriftHalfAngleGates K h Q t ω
    gates.countP ControlledRotationGate.isRotation = 2 * n ∧
      gates.countP (fun g => !g.isRotation) = 2 * n := by
  simp [qDriftHalfAngleGates, List.countP_flatMap, Function.comp_def,
    ControlledRotationGate.halfAngle, ControlledRotationGate.isRotation, List.countP_cons,
    List.ofFn_const, Nat.mul_comm]

variable (hQ : ∀ i, star (Q i).val * (K i).val * (Q i).val = -(K i).val)

include hQ in
/-- Each expanded path implements the same joint operator as its native controlled path. -/
theorem denote_qDriftHalfAngleGates (t : ℝ) {n : ℕ} (ω : Fin n → ι) :
    StraightLine.denote ControlledRotationGate.program (qDriftHalfAngleGates K h Q t ω) =
      (UnitaryProgram.sequence (qDriftGates (controlledHamiltonian H ∘ K) h t ω)).toOperator := by
  let s := (∑ j, h j) * (t / n)
  let native i := hamiltonianGate (controlledHamiltonian H (K i)) s
  rw [qDriftHalfAngleGates, StraightLine.denote_flatMap native _ _
    (fun i => (ControlledRotationGate.denote_halfAngle (K i) (Q i) (hQ i) s).trans
      ((toOperator_hamiltonianGate _ _).trans
        (hamiltonianRotation_controlledHamiltonian _ _)).symm)]
  simp only [StraightLine.denote, StraightLine.program, List.map_ofFn]
  rfl

include hQ in
/-- The mixture of the expanded programs meets the original half-diamond error budget. -/
theorem half_diamondNorm_qDriftHalfAngleGates_sub_le (hh : ∀ i, 0 ≤ h i)
    (hK : ∀ i, ‖(K i).val‖ ≤ 1) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let n := qDriftSteps (∑ i, h i) t ε
    let Φ := ∑ ω : Fin n → ι, (qDriftPathWeight h ω : ℂ) •
      (StraightLine.program ControlledRotationGate.program
        (qDriftHalfAngleGates K h Q t ω)).toChannel.toSuperoperator
    let U := hamiltonianRotation (∑ i, h i • K i) t
    (Φ - (ofIsometry (controlled (unitaryHom U))).toSuperoperator).diamondNorm / 2 ≤ ε := by
  have hp := (controlledQDrift_precision_and_cost K h hh hK t hε).1
  rw [toSuperoperator_qDriftAverage_eq_sum_programs] at hp
  dsimp only
  simpa only [UnitaryProgram.toChannel_eq_of_toOperator_eq
    (denote_qDriftHalfAngleGates K h Q hQ t _)] using hp

include hQ in
/-- The half-angle compiler meets the half-diamond tolerance on the mixture. Each sampled
list implements its own controlled path exactly, using two rotations and two auxiliary
operations per draw. The rounding bound uses the original Hamiltonian strengths. -/
theorem qDriftHalfAngleGates_precision_and_cost (hh : ∀ i, 0 ≤ h i)
    (hK : ∀ i, ‖(K i).val‖ ≤ 1) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let n := qDriftSteps (∑ i, h i) t ε
    let gates := fun ω : Fin n → ι => qDriftHalfAngleGates K h Q t ω
    let Φ := ∑ ω : Fin n → ι, (qDriftPathWeight h ω : ℂ) •
      (StraightLine.program ControlledRotationGate.program (gates ω)).toChannel.toSuperoperator
    let U := hamiltonianRotation (∑ i, h i • K i) t
    (Φ - (ofIsometry (controlled (unitaryHom U))).toSuperoperator).diamondNorm / 2 ≤ ε ∧
      (n : ℝ) ≤ 2 * ((∑ i, h i) * t) ^ 2 / ε + 1 ∧
      ∀ ω, StraightLine.denote ControlledRotationGate.program (gates ω) =
          controlledOp (qDriftPathUnitary K h t ω).val ∧
        (gates ω).length = 4 * n ∧
        (gates ω).countP ControlledRotationGate.isRotation = 2 * n ∧
        (gates ω).countP (fun g => !g.isRotation) = 2 * n := by
  intro n gates Φ U
  refine ⟨half_diamondNorm_qDriftHalfAngleGates_sub_le K h Q hQ hh hK t hε,
    qDriftSteps_le hε, fun ω => ⟨?_, ?_, qDriftHalfAngleGates_counts K h Q t ω⟩⟩
  · exact (denote_qDriftHalfAngleGates K h Q hQ t ω).trans
      ((toOperator_sequence_qDriftGates _ h t ω).trans (qDriftPathUnitary_controlled K h t ω))
  · simp [gates, qDriftHalfAngleGates, List.length_flatMap, Function.comp_def,
      ControlledRotationGate.halfAngle, List.ofFn_const, Nat.mul_comm]

end

end QuantumProgram
