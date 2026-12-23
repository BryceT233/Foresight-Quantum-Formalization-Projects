/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.PhaseCompiler

/-! # Precision and expected resources for structured phase synthesis

The symbolic phase count controls the total approximation error and the number
of RUS invocations. H and CNOT are exact, and scalar phases disappear only in
the final channel comparison. All bounds count repetitions with multiplicity.
-/

@[expose] public section

open Qudit
open scoped ENNReal

namespace QuantumProgram.ThreeFifths

open StraightLine
open Parametric (Instruction)

variable {n : ℕ} (c : StructuredCircuit (Instruction n))

/-- Number of phase instructions executed by the source plan. -/
def phases := c.weightedCost phaseWeight

/-- Gate count before translation, including scalar instructions. -/
def size := c.weightedCost (fun _ => (1 : ℕ))

/-- Emit the fixed alphabet at the chosen resolution. -/
noncomputable def word (N : ℕ) := c.expand (emit N ∘ encode N)

/-- Original instruction stream in execution order. -/
def source := c.expand (fun g => [g])

/-- The gate count bounds the phase count even for empty plans. -/
theorem phases_le_size : phases c ≤ size c := by
  apply c.weightedCost_mono
  intro g
  cases g <;> simp [phaseWeight]

/-- Length bound for the complete fixed-alphabet word. -/
theorem word_length {N : ℕ} (hN : 0 < N) : (word c N).length ≤ size c * limit N := by
  rw [word, StructuredCircuit.length_expand]
  exact c.weightedCost_le_of_forall (fun g => block_length hN g)

/-- Only source phase letters can emit RUS calls. -/
theorem word_calls {N : ℕ} (hN : 0 < N) :
    (word c N).countP isPhase ≤ phases c * limit N := by
  rw [word, StructuredCircuit.countP_expand, phases, ← Nat.nsmul_eq_mul,
    ← StructuredCircuit.weightedCost_nsmul]
  apply c.weightedCost_mono
  intro g
  cases g with
  | phaseGate a r =>
    rw [phaseWeight, one_nsmul]
    exact (List.countP_le_length ..).trans (block_length hN (.phaseGate a r))
  | h | cnot | scalarGate => simp [encode, emit, phaseWeight, isPhase]

/-- Operator error against the chosen phase representative before taking channels. -/
theorem word_error {N : ℕ} (hN : 0 < N) :
    ‖denote (FixedPhase.act angle) (word c N) - denote representative (source c)‖ ≤
      phases c * (12 / (N : ℝ)) := by
  rw [source, denote_expand]
  simp only [denote_singleton]
  refine (denote_expand_error_le (FixedPhase.act angle) (emit N ∘ encode N) representative _
    (block_error hN) c).trans_eq ?_
  simpa only [nsmul_eq_mul, phases] using c.weightedCost_nsmul phaseWeight (12 / (N : ℝ))

/-- Half-diamond error for the actual terminating kernel relative to the original source. -/
theorem output_error {N : ℕ} (hN : 0 < N) :
    (((compile (word c N)).outputKernel.process 0 0).toSuperoperator -
      (program Instruction.program (source c)).toChannel.toSuperoperator).diamondNorm / 2 ≤
      phases c * (12 / (N : ℝ)) := by
  rw [output, ite_eq_left rfl, ← channel_eq, div_le_iff₀ zero_lt_two, mul_comm _ (2 : ℝ)]
  exact (QuantumChannel.diamondNorm_ofUnitary_sub_le
    (program (FixedPhase.act angle) (word c N)).unitaryOperator
    (program representative (source c)).unitaryOperator).trans
      (mul_le_mul_of_nonneg_left (word_error c hN) zero_le_two)

/-- Bound on expected Toffolis including every retry, weighted by initial trace. -/
theorem toffoli_bound {N : ℕ} (hN : 0 < N) (s : CQState (Fin 2) (qubitMemory n)) :
    expectedCost toffoliModel (compile (word c N)) s ≤
      ((phases c * limit N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (16 / 5) * s.mass := by
  rw [expectedToffolis]
  exact mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr (word_calls c hN)) _) _

/-- Resolution needed for m phase instructions at a positive tolerance ε. -/
noncomputable def resolution (m : ℕ) (ε : ℝ) : ℕ := max 1 ⌈12 * (m : ℝ) / ε⌉₊

/-- A positive resolution even for scalar-only or empty programs. -/
theorem resolution_pos (m : ℕ) (ε : ℝ) : 0 < resolution m ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

/-- Rational budgets give the same resolution using executable rational arithmetic. -/
def rationalResolution (m : ℕ) (ε : ℚ) : ℕ := max 1 ⌈12 * (m : ℚ) / ε⌉₊

theorem rationalResolution_eq (m : ℕ) (ε : ℚ) :
    rationalResolution m ε = resolution m ε := by
  unfold rationalResolution resolution
  rw [← Int.ceil_toNat, ← Int.ceil_toNat, ← Rat.ceil_cast (α := ℝ)]
  push_cast
  rfl

/-- The phase count used by the executable allocator. -/
def Input.phaseWeight : Input n → ℕ
  | .phase _ _ => 1
  | _ => 0

/-- Executable synthesis for rational input. Supply coordinates within 2/N of the
desired unit phase, with N computed by `rationalResolution` from the total phase count. -/
def synthesize (ε : ℚ) (p : StructuredCircuit (Input n)) : List (FixedPhase.Gate n) :=
  p.expand (emit (rationalResolution (p.weightedCost Input.phaseWeight) ε))

/-- Round one copy of each syntax node, retaining symbolic repeats. -/
noncomputable def encodePlan (N : ℕ) (p : StructuredCircuit (Instruction n)) :
    StructuredCircuit (Input n) :=
  p.map (encode N)

private theorem encodePlan_count (N : ℕ) :
    (encodePlan N c).weightedCost Input.phaseWeight = phases c := by
  rw [encodePlan, StructuredCircuit.weightedCost_map, phases]
  exact congrArg (fun price => c.weightedCost price) (funext fun g => by cases g <;> rfl)

/-- The rational compiler produces precisely the word used in the semantic bounds. -/
theorem synthesize_encode (ε : ℚ) :
    synthesize ε (encodePlan (resolution (phases c) ε) c) =
      word c (resolution (phases c) ε) := by
  rw [synthesize, encodePlan_count, rationalResolution_eq, encodePlan, StructuredCircuit.expand_map,
    word]

/-- Any upper bound on the number of phase letters suffices for budget allocation. -/
theorem budget {m : ℕ} (hm : phases c ≤ m) {ε : ℝ} (he : 0 < ε) :
    phases c * (12 / (resolution m ε : ℝ)) ≤ ε := by
  have h : 12 * (m : ℝ) / ε ≤ resolution m ε :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast resolution_pos m ε)]
  rw [div_le_iff₀ he] at h
  linarith [show (phases c : ℝ) ≤ m by exact_mod_cast hm]

/-- Complete contract for a structured plan at the requested positive precision. -/
theorem precision {ε : ℝ} (he : 0 < ε) :
    let N := resolution (phases c) ε
    let xs := word c N
    Lossless (compile xs) ∧
      (((compile xs).outputKernel.process 0 0).toSuperoperator -
        (program Instruction.program (source c)).toChannel.toSuperoperator).diamondNorm / 2 ≤ ε ∧
      xs.length ≤ size c * limit N ∧
      ∀ s, expectedCost toffoliModel (compile xs) s ≤
        ((phases c * limit N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (16 / 5) * s.mass := by
  have hp := resolution_pos (phases c) ε
  exact ⟨lossless _, (output_error c hp).trans (budget c le_rfl he), word_length c hp,
    toffoli_bound c hp⟩

end QuantumProgram.ThreeFifths
