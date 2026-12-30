/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/FourGateMeasurementUniversal.lean,
hsCnotToffoli_measurement_universal. Here exists_compile uses the unbounded
retry command and its full output kernel, keeping the failed histories.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.PhaseInstrument
import FQFP.QuantumProgram.Semantics.Cost.Comparison

/-! # Measurement-assisted synthesis with H, S, CNOT and Toffoli

A word uses H and CNOT directly. Each phase instruction prepares a fresh
ancilla pair per attempt, measures it, corrects the data on failure and retries.
The two auxiliary qubits are internal to the instrument. Its price is per attempt.
-/

@[expose] public noncomputable section

open Qudit
open scoped ENNReal

namespace QuantumProgram.ThreeFifths

open RepeatUntilSuccess StraightLine

variable {n : ℕ}

/-- Replace the fixed phase by a corrected measurement loop. -/
def instruction : FixedPhase.Gate n → Command (Fin 2) Unit (qubitMemory n)
  | .inl r => .channel fun _ => (FixedPhase.act angle (.inl r)).toChannel
  | .inr (.inl r) => .channel fun _ => (FixedPhase.act angle (.inr (.inl r))).toChannel
  | .inr (.inr r) => run (instrument r)

/-- Execute a word in chronological order, sharing a single classical flag. -/
def compile (xs : List (FixedPhase.Gate n)) : Command (Fin 2) Unit (qubitMemory n) :=
  .forList xs instruction

private theorem instruction_lossless (g : FixedPhase.Gate n) : Lossless (instruction g) := by
  rcases g with r | r | r
  · exact Lossless.channel _
  · exact Lossless.channel _
  · exact (implements r).lossless (by norm_num)

/-- All terminal mass is recovered even for a word with multiple loops. -/
theorem lossless (xs : List (FixedPhase.Gate n)) : Lossless (compile xs) := by
  exact Lossless.forList xs fun g _ => instruction_lossless g

private theorem step_output (g : FixedPhase.Gate n) (i : Fin 2) :
    ((instruction g).outputProcess 0 i).toSuperoperator =
      if i = 0 then (FixedPhase.act angle g).toChannel.toSuperoperator else 0 := by
  have hc (Φ : QuantumChannel (qubitMemory n) (qubitMemory n)) :
      ((Command.channel (Cell := Unit) (fun _ : Fin 2 => Φ)).outputProcess 0 i).toSuperoperator =
        if i = 0 then Φ.toSuperoperator else 0 := by
    apply Command.outputProcess_eq_iff.mpr
    intro s hs
    rw [Configuration.terminalOp_singleton (d := ⟨none, s.map Φ⟩) rfl,
      Configuration.terminalOp_terminal]
    simp only [CQState.map, hs, eq_comm]
    split <;> rfl
  rcases g with r | r | r
  · exact hc _
  · exact hc _
  · exact (implements r).run_output (by norm_num) 0 i

/-- The output kernel of the compiled word agrees with the ideal channel at flag zero.
There is no residual output in the retry store. -/
theorem output (xs : List (FixedPhase.Gate n)) (i : Fin 2) :
    ((compile xs).outputKernel.process 0 i).toSuperoperator =
      if i = 0 then (program (FixedPhase.act angle) xs).toChannel.toSuperoperator else 0 := by
  induction xs with
  | nil =>
    rw [toChannel_program_nil]
    apply Command.outputProcess_eq_iff.mpr
    intro s hs
    rw [Configuration.terminalOp_singleton (d := ⟨none, s⟩) rfl,
      Configuration.terminalOp_terminal, hs]
    fin_cases i <;> rfl
  | cons g xs ih =>
    rw [toChannel_program_cons]
    refine (Command.outputProcess_seq_of_single (compile xs) i (step_output g)).trans ?_
    change ((compile xs).outputKernel.process 0 i).toSuperoperator ∘ₗ _ = _
    rw [ih]
    split <;> rfl

/-- Every target channel of a unitary admits an almost surely terminating implementation
at any positive half-diamond tolerance. -/
theorem exists_compile (U : unitary (Operator (qubitMemory n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ xs : List (FixedPhase.Gate n), Lossless (compile xs) ∧
      ((compile xs).outputKernel.process 0 1).toSuperoperator = 0 ∧
      (((compile xs).outputKernel.process 0 0).toSuperoperator -
        (QuantumChannel.ofUnitary U).toSuperoperator).diamondNorm / 2 ≤ ε := by
  obtain ⟨xs, hx⟩ := FixedPhase.exists_word irrational U hε
  refine ⟨xs, lossless xs, ?_, ?_⟩ <;> rw [output]
  · rfl
  · exact hx

/-- Per-instruction expected price at unit trace, with a reset for each loop. -/
def price (model : CostModel (qubitMemory n)) : FixedPhase.Gate n → ℝ≥0∞
  | .inl r => model.channelCost (FixedPhase.act angle (.inl r)).toChannel
  | .inr (.inl r) => model.channelCost (FixedPhase.act angle (.inr (.inl r))).toChannel
  | .inr (.inr r) =>
    model.assignmentCost + (model.measurementCost (instrument r) : ℝ≥0∞) * ENNReal.ofReal (8 / 5)

/-- Exact expected cost of the executable program, including every failed attempt. -/
theorem cost (model : CostModel (qubitMemory n)) (xs : List (FixedPhase.Gate n))
    (s : CQState (Fin 2) (qubitMemory n)) :
    expectedCost model (compile xs) s = weightedCost (price model) xs * s.mass := by
  refine expectedCost_forList_eq_sum model xs instruction (price model)
    (fun g _ => instruction_lossless g) ?_ s
  rintro (r | r | r) _ t
  · rfl
  · rfl
  · rw [instruction, (implements r).cost (by norm_num), price]
    have he : 1 - ENNReal.ofReal (3 / 8) = ENNReal.ofReal (5 / 8) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [he, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
    norm_num

/-- Flag exactly the letters that consume a random number of attempts. -/
def isPhase : FixedPhase.Gate n → Bool
  | .inr (.inr _) => true
  | _ => false

/-- Count Toffolis inside each measurement. The correction uses only S gates. -/
def toffoliModel : CostModel (qubitMemory n) where
  measurementCost _ := gates.countP (· == .toffoli)

/-- Each phase costs 16/5 Toffolis on average, weighted by the trace reaching the word. -/
theorem expectedToffolis (xs : List (FixedPhase.Gate n)) (s : CQState (Fin 2) (qubitMemory n)) :
    expectedCost toffoliModel (compile xs) s =
      xs.countP isPhase * ENNReal.ofReal (16 / 5) * s.mass := by
  have hp : price (toffoliModel (n := n)) =
      fun g => if isPhase g then ENNReal.ofReal (16 / 5) else 0 := by
    funext g
    rcases g with r | r | r
    · simp [price, isPhase, toffoliModel]
    · simp [price, isPhase, toffoliModel]
    · simp only [price, isPhase, toffoliModel, counts.2.1, Nat.cast_zero, zero_add,
        Nat.cast_ofNat, ↓reduceIte]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
  rw [cost, hp, weightedCost_indicator, nsmul_eq_mul]

end QuantumProgram.ThreeFifths
