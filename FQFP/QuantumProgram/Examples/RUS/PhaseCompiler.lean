/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.PhaseSearch
public import FQFP.QuantumProgram.Examples.RUS.Synthesis

/-! # Compiling rational phase data into an executable word

The executable interface uses only wire embeddings, rational coordinates and natural
numbers. For real instructions, `encode` specifies the required coordinate rounding.
Global phases can be dropped only for unconditional channel semantics.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.ThreeFifths

open StraightLine
open Parametric (Instruction)

variable {n : ℕ}

/-- Finite input for one instruction, including an empty block for a scalar phase. -/
inductive Input (n : ℕ) where
  | h (r : Fin 1 ↪ Fin n)
  | cnot (r : Fin 2 ↪ Fin n)
  | phase (r : Fin 1 ↪ Fin n) (target : Point)
  | skip

/-- Synthesize an actual list from rational data using forward powers only. -/
def emit (N : ℕ) : Input n → List (FixedPhase.Gate n)
  | .h r => [.inl r]
  | .cnot r => [.inr (.inl r)]
  | .phase r t => List.replicate (search N t) (.inr (.inr r))
  | .skip => []

/-- Translate a real input to the rational interface at the specified resolution. -/
noncomputable def encode (N : ℕ) : Instruction n → Input n
  | .h r => .h r
  | .cnot r => .cnot r
  | .phaseGate a r => .phase r (sample N a.value)
  | .scalarGate _ => .skip

/-- Canonical representative for the channel of an instruction. -/
noncomputable def representative : Instruction n → UnitaryProgram (qubitMemory n)
  | .scalarGate _ => .sequence []
  | g => g.program

private theorem representative_channel (g : Instruction n) :
    (representative g).toChannel = g.program.toChannel := by
  cases g with
  | scalarGate a =>
    symm
    exact UnitaryProgram.toChannel_eq_iff_exists_phase.mpr
      ⟨_, Complex.norm_exp_ofReal_mul_I a.value, Parametric.toOperator_scalarGate a⟩
  | h | cnot | phaseGate => rfl

/-- Erasing the scalar letters preserves the channel of the whole word. -/
theorem channel_eq (xs : List (Instruction n)) :
    (program representative xs).toChannel = (program Instruction.program xs).toChannel := by
  induction xs with
  | nil => rfl
  | cons g xs ih => rw [toChannel_program_cons, toChannel_program_cons, ih, representative_channel]

/-- A rational input meeting the rounding contract implements the desired local phase,
including on an entangled register. -/
theorem emit_phase_error {N : ℕ} (hN : 0 < N) (r : Fin 1 ↪ Fin n) {t : Point} {a : ℝ}
    (ht : ‖factor a - value t‖ ≤ 2 / N) :
    ‖denote (FixedPhase.act angle) (emit N (.phase r t)) -
      (Instruction.phase a r).program.toOperator‖ ≤ 12 / N := by
  exact (FixedPhase.norm_denote_replicate_phase_sub_le angle r (search N t) a).trans
    (search_spec hN ht).2

/-- Only variable phases incur approximation error and consume RUS calls. -/
def phaseWeight : Instruction n → ℕ
  | .phaseGate _ _ => 1
  | _ => 0

/-- A local certificate in the form required by structured error propagation. -/
theorem block_error {N : ℕ} (hN : 0 < N) (g : Instruction n) :
    ‖denote (FixedPhase.act angle) (emit N (encode N g)) - (representative g).toOperator‖ ≤
      phaseWeight g * (12 / (N : ℝ)) := by
  cases g with
  | phaseGate a r =>
    rw [phaseWeight, Nat.cast_one, one_mul]
    exact emit_phase_error hN r (sample_error hN a.value)
  | scalarGate a =>
    rw [encode, emit, denote_nil, representative]
    change ‖(1 : Operator (qubitMemory n)) - 1‖ ≤ _
    simp [phaseWeight]
  | h r | cnot r =>
    rw [encode, emit, denote_singleton]
    simp [representative, FixedPhase.act, phaseWeight]

/-- Instructions in the final word, including directly executed H and CNOT. -/
theorem block_length {N : ℕ} (hN : 0 < N) (g : Instruction n) :
    (emit N (encode N g)).length ≤ limit N := by
  have h : 0 < limit N := by unfold limit; positivity
  cases g with
  | phaseGate a r =>
    rw [encode, emit, List.length_replicate]
    exact search_le_limit N _
  | h | cnot => exact h
  | scalarGate => exact Nat.zero_le _

end QuantumProgram.ThreeFifths
