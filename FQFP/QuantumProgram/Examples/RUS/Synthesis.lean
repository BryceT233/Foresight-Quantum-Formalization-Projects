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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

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

private theorem step_output (g : FixedPhase.Gate n) (s : CQState (Fin 2) (qubitMemory n))
    (hs : s.store = 0) (i : Fin 2) :
    (Configuration.mk (some (instruction g)) s).terminalOp i =
      if i = 0 then (FixedPhase.act angle g).toChannel.toSuperoperator s.op else 0 := by
  have hc (Φ : QuantumChannel (qubitMemory n) (qubitMemory n)) :
      (Configuration.mk (Cell := Unit) (some (.channel fun _ => Φ)) s).terminalOp i =
        if i = 0 then Φ.toSuperoperator s.op else 0 := by
    rw [Configuration.terminalOp_singleton (d := ⟨none, s.map Φ⟩) rfl,
      Configuration.terminalOp_terminal]
    simp only [CQState.map, hs, eq_comm]
  rcases g with r | r | r
  · exact hc _
  · exact hc _
  · rw [← Command.outputProcess_apply, hs]
    change ((run (instrument r)).outputKernel.process 0 i).toSuperoperator s.op = _
    rw [(implements r).run_output (by norm_num)]
    split <;> rfl

/-- The output kernel of the compiled word agrees with the ideal channel at flag zero.
There is no residual output in the retry store. -/
theorem output (xs : List (FixedPhase.Gate n)) (i : Fin 2) :
    ((compile xs).outputKernel.process 0 i).toSuperoperator =
      if i = 0 then (program (FixedPhase.act angle) xs).toChannel.toSuperoperator else 0 := by
  induction xs with
  | nil =>
    rw [toChannel_program_nil]
    apply LinearMap.ext_on CStarAlgebra.span_nonneg
    intro A hA
    let s : CQState (Fin 2) (qubitMemory n) := ⟨0, A, LinearMap.nonneg_iff_isPositive.mp hA⟩
    change ((Command.skip : Command (Fin 2) Unit _).outputProcess s.store i).toSuperoperator
      s.op = _
    rw [Command.outputProcess_apply, Configuration.terminalOp_singleton (d := ⟨none, s⟩) rfl,
      Configuration.terminalOp_terminal]
    fin_cases i <;> rfl
  | cons g xs ih =>
    rw [toChannel_program_cons]
    apply LinearMap.ext_on CStarAlgebra.span_nonneg
    intro A hA
    let s : CQState (Fin 2) (qubitMemory n) := ⟨0, A, LinearMap.nonneg_iff_isPositive.mp hA⟩
    let c := Configuration.mk (some (instruction g)) s
    change (((instruction g).seq (compile xs)).outputProcess s.store i).toSuperoperator s.op = _
    rw [Command.outputProcess_apply, Configuration.terminalOp_seq, tsum_fintype, Fin.sum_univ_two,
      ← Command.outputProcess_apply, ← Command.outputProcess_apply]
    change ((compile xs).outputKernel.process 0 i).toSuperoperator (c.terminalOp 0) +
      ((compile xs).outputKernel.process 1 i).toSuperoperator (c.terminalOp 1) = _
    unfold c
    rw [step_output g s rfl, step_output g s rfl, ite_eq_left rfl,
      ite_eq_right (by decide), map_zero, add_zero, ih]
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
