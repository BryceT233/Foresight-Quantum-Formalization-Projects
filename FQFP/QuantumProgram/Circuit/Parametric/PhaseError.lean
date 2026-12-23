/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Postulates/API/ApproxErrorTight.lean, Evolution.exists_factorisation_gateError_ge.
replicate_globalPhase_error_mem_Icc uses the same phase perturbation and Jordan bound
on actual instruction lists. The channel comparison and rational budgets use FQFP semantics.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Equivalence
public import FQFP.QuantumProgram.Circuit.Parametric.Relations
public import FQFP.QuantumProgram.Circuit.StraightLine.Approximate
import FQFP.QuantumProgram.Register.Permutation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Linear accumulation of global phase errors

Each scalar gate approximates an empty block. The repeated circuit has linear
operator error at small total angle, while the channel stays exactly unchanged.
-/

public section

open Qudit Complex

namespace QuantumProgram.Parametric

variable (n k : ℕ)

/-- Repeating the same scalar instruction adds its angle, including on zero wires. -/
theorem denote_replicate_globalPhase (δ : ℝ) :
    denote (List.replicate k (.globalPhase (n := n) δ)) =
      (Instruction.globalPhase (n := n) (k * δ)).program.toOperator := by
  induction k with
  | zero => simp [denote, StraightLine.denote_nil, toOperator_globalPhase]
  | succ k ih =>
    rw [List.replicate_succ, denote, StraightLine.denote_cons]
    unfold denote at ih
    rw [ih, globalPhase_mul, Nat.cast_succ, add_mul, one_mul, add_comm δ]

/-- The channel forgets the entire accumulated phase, without an angle restriction. -/
theorem toChannel_replicate_globalPhase (δ : ℝ) :
    (StraightLine.program Instruction.program
      (List.replicate k (.globalPhase (n := n) δ))).toChannel =
      (StraightLine.program Instruction.program []).toChannel := by
  refine UnitaryProgram.toChannel_eq_iff_exists_phase.mpr
    ⟨_, norm_exp_ofReal_mul_I (k * δ), ?_⟩
  exact (denote_replicate_globalPhase n k δ).trans (toOperator_globalPhase _)

/-- Exact chord length for the operator error of the repeated phase. -/
theorem replicate_globalPhase_error (δ : ℝ) :
    ‖denote (List.replicate k (.globalPhase (n := n) δ)) - denote []‖ =
      ‖exp (I * ↑((k : ℝ) * δ)) - 1‖ := by
  let v : UnitState (qubitMemory n) := UnitState.ofBasis (registerBasis (ZBasis 2) n) (fun _ => 0)
  let : Nontrivial (qubitMemory n).state := (Density.pure v).nontrivialState
  have hone : ‖(1 : Operator (qubitMemory n))‖ = 1 :=
    ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := (qubitMemory n).state)
  rw [denote_replicate_globalPhase, toOperator_globalPhase, mul_comm I]
  change ‖_ - (1 : Operator (qubitMemory n))‖ = _
  rw [← show ∀ z : ℂ, (z - 1) • (1 : Operator (qubitMemory n)) = z • 1 - 1 from
    fun z => by rw [sub_smul, one_smul], norm_smul, hone, mul_one]

/-- The operator error attains the linear scale up to a factor of two over π.
The upper bound follows from a per-gate angle bound, even for an empty list. -/
theorem replicate_globalPhase_error_mem_Icc (δ : ℝ) (hd : 0 ≤ δ)
    (ht : k * δ ≤ Real.pi) :
    ‖denote (List.replicate k (.globalPhase (n := n) δ)) - denote []‖ ∈
      Set.Icc (2 / Real.pi * (k * δ)) (k * δ) := by
  rw [replicate_globalPhase_error]
  constructor
  · rw [norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have hs := Real.mul_le_sin (show 0 ≤ k * δ / 2 by positivity) (by linarith)
    exact le_trans (by linarith) (le_abs_self _)
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k * δ by positivity)] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * δ))

/-- The repeated block has a compositional certificate at the sum of the individual
budgets. Any budget below the Jordan bound fails despite exact channel equality. -/
theorem replicate_globalPhase_within (δ ε : ℚ≥0) (ht : k * (δ : ℝ) ≤ Real.pi)
    (he : (ε : ℝ) < 2 / Real.pi * (k * (δ : ℝ))) :
    let xs := List.replicate k (.globalPhase (n := n) (δ : ℝ))
    StraightLine.Within Instruction.program (k * δ) xs [] ∧
      ¬ StraightLine.Within Instruction.program ε xs [] := by
  have h : StraightLine.Within Instruction.program δ
      [.globalPhase (n := n) (δ : ℝ)] [] := by
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (δ : ℝ))
    have heq := replicate_globalPhase_error n 1 δ
    simp only [List.replicate_one, Nat.cast_one, one_mul] at heq
    exact heq.trans_le (h1.trans_eq (by simp))
  exact ⟨by simpa using h.replicate k,
    fun hw => he.not_ge ((replicate_globalPhase_error_mem_Icc n k δ (by positivity) ht).1.trans hw)⟩

/-- A half-turn can be erased in a sequential circuit, but the same replacement
changes the controlled channel. This holds even with no target wires. -/
theorem globalPhase_pi_counterexample :
    let p := StraightLine.program Instruction.program [.globalPhase (n := n) Real.pi]
    let q := StraightLine.program Instruction.program ([] : List (Instruction n))
    p.toChannel = q.toChannel ∧ p.controlled.toChannel ≠ q.controlled.toChannel := by
  intro p q
  refine ⟨by simpa only [List.replicate_one] using toChannel_replicate_globalPhase n 1 Real.pi,
    fun h => ?_⟩
  have he : p.toOperator = q.toOperator := UnitaryProgram.toChannel_controlled_eq_iff.mp h
  have hnorm := replicate_globalPhase_error n 1 Real.pi
  rw [List.replicate_one, Nat.cast_one, one_mul, mul_comm I, exp_pi_mul_I] at hnorm
  change ‖p.toOperator - q.toOperator‖ = _ at hnorm
  rw [he, sub_self, norm_zero, eq_comm, norm_eq_zero] at hnorm
  norm_num at hnorm

end QuantumProgram.Parametric
