/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.RUS.Precision
public import FQFP.QuantumProgram.Circuit.PauliString.Simulation
import FQFP.QuantumProgram.Circuit.PauliString.Synthesis

/-! # Quantitative measurement-assisted universality

Split ε equally between Pauli product-formula error and finite-alphabet synthesis.
The generator coefficients are chosen once per unitary, independently of ε.
The real-valued front end specifies the source and its rounded data. The rational
compiler runs on those data. Word length counts phase calls, not individual retries.
-/

@[expose] public noncomputable section

open Qudit
open scoped ENNReal

namespace QuantumProgram.ThreeFifths

open Parametric (Instruction)
open StraightLine

variable {n : ℕ}

/-- A flat instruction stream as a structured program in the same execution order. -/
def plan : List (Instruction n) → StructuredCircuit (Instruction n) :=
  StructuredCircuit.ofList

theorem source_plan (gs : List (Instruction n)) : source (plan gs) = gs := by
  rw [source, plan, StructuredCircuit.expand_ofList, ← List.flatMap_def, List.flatMap_singleton']

theorem size_plan (gs : List (Instruction n)) : size (plan gs) = gs.length := by
  simp [size, plan, StructuredCircuit.weightedCost_ofList, List.map_const']

/-- Add any independently certified source error to the phase synthesis budget. -/
theorem output_error_of_approx (c : StructuredCircuit (Instruction n))
    (U : unitary (Operator (qubitMemory n))) {δ ε : ℝ} (he : 0 < ε)
    (h : ‖Parametric.denote (source c) - U.val‖ ≤ δ) :
    let xs := word c (resolution (phases c) ε)
    (((compile xs).outputKernel.process 0 0).toSuperoperator -
      (QuantumChannel.ofUnitary U).toSuperoperator).diamondNorm / 2 ≤ ε + δ := by
  intro xs
  let A := ((compile xs).outputKernel.process 0 0).toSuperoperator
  let B := (program Instruction.program (source c)).toChannel.toSuperoperator
  let C := (QuantumChannel.ofUnitary U).toSuperoperator
  have ht : (A - C).diamondNorm ≤ (A - B).diamondNorm + (B - C).diamondNorm := by
    apply Superoperator.diamondNorm_le
    intro X hX
    have hab := (A - B).traceNorm_amplify_le_diamondNorm X hX
    have hbc := (B - C).traceNorm_amplify_le_diamondNorm X hX
    rw [Superoperator.amplify_sub_apply] at hab hbc ⊢
    exact (LinearMap.traceNorm_sub_triangle ..).trans (add_le_add hab hbc)
  have hab : (A - B).diamondNorm / 2 ≤ ε := (precision c he).2.1
  have hbc : (B - C).diamondNorm ≤ 2 * δ :=
    (PauliString.synthesis_readout.{0} _ U h).1
  change (A - C).diamondNorm / 2 ≤ _
  linarith

/-- Uniform length of the parameterized source at half the requested tolerance. -/
def sourceBound (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈(2 ^ n * Real.pi) ^ 2 / (ε / 2)⌉₊ * (4 ^ n * (2 * (n - 1) + (4 * n + 1) + 1))

/-- Uniform worst-case number of emitted letters, hence also of RUS calls. -/
def wordBound (n : ℕ) (ε : ℝ) : ℕ :=
  sourceBound n ε * limit (resolution (sourceBound n ε) (ε / 2))

/-- Increasing the allowed phase count can only increase the worst-case search bound. -/
theorem limit_resolution_mono {m M : ℕ} (hm : m ≤ M) {ε : ℝ} (he : 0 < ε) :
    limit (resolution m ε) ≤ limit (resolution M ε) := by
  have h : resolution m ε ≤ resolution M ε :=
    max_le_max le_rfl (Nat.ceil_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)) he.le))
  exact Nat.mul_le_mul h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

/-- Build the Pauli product formula at half tolerance from supplied generator coefficients. -/
def pauliPlan (a : (Fin n → Fin 4) → ℝ) (ε : ℝ) :=
  plan (PauliString.trotterGates (PauliString.words n) (a ∘ PauliString.words n) 1
    (trotterSteps (PauliString.terms a) 1 (ε / 2)))

/-- Compile the parameterized source using its actual phase count for the second half. -/
def approximate (a : (Fin n → Fin 4) → ℝ) (ε : ℝ) :=
  let c := pauliPlan a ε
  word c (resolution (phases c) (ε / 2))

/-- One Pauli expansion works at every precision. The bound covers the same executable
word for which the output kernel, termination and expected Toffolis are certified. -/
theorem quantitative_universality (U : unitary (Operator (qubitMemory n))) :
    ∃ a : (Fin n → Fin 4) → ℝ, ∀ ε : ℝ, 0 < ε →
      let xs := approximate a ε
      Lossless (compile xs) ∧ ((compile xs).outputKernel.process 0 1).toSuperoperator = 0 ∧
      (((compile xs).outputKernel.process 0 0).toSuperoperator -
        (QuantumChannel.ofUnitary U).toSuperoperator).diamondNorm / 2 ≤ ε ∧
      xs.length ≤ wordBound n ε ∧
      ∀ s, expectedCost toffoliModel (compile xs) s ≤
        (wordBound n ε : ℝ≥0∞) * ENNReal.ofReal (16 / 5) * s.mass := by
  obtain ⟨a, ha⟩ := PauliString.exists_unitary_synthesis U
  refine ⟨a, fun ε he => ?_⟩
  intro xs
  let c := pauliPlan a ε
  have hh := half_pos he
  obtain ⟨hr, hu, hl, _⟩ := ha (ε / 2) hh
  have hc : size c ≤ sourceBound n ε := by
    rw [show c = pauliPlan a ε from rfl, pauliPlan, size_plan]
    exact hl.trans (Nat.mul_le_mul_right _ hr)
  have hN := resolution_pos (phases c) (ε / 2)
  have hm := limit_resolution_mono ((phases_le_size c).trans hc) hh
  have hb : xs.length ≤ wordBound n ε := (word_length c hN).trans (Nat.mul_le_mul hc hm)
  refine ⟨lossless _, by rw [output]; rfl, ?_, hb, ?_⟩
  · have hs : ‖Parametric.denote (source c) - U.val‖ ≤ ε / 2 := by
      unfold c pauliPlan
      rw [source_plan]
      exact hu
    exact (output_error_of_approx c U hh hs).trans_eq (add_halves ε)
  · intro s
    rw [expectedToffolis]
    exact mul_le_mul_left (mul_le_mul_left
      (Nat.cast_le.mpr ((List.countP_le_length ..).trans hb)) _) _

end QuantumProgram.ThreeFifths
