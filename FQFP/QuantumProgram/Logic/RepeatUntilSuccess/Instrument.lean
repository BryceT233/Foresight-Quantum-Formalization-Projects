/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Semantics.Output.While
public import FQFP.QuantumProgram.Semantics.Output.Process
public import FQFP.QuantumProgram.Semantics.Cost.Bounds
public import FQFP.QuantumProgram.Semantics.Termination.Lossless
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Repeat a corrected instrument until success

The store starts at one. Outcome zero exits and outcome one retries. A retry
must preserve the entire unnormalized input up to its fixed probability.
-/

@[expose] public noncomputable section

open Qudit
open scoped ENNReal

namespace QuantumProgram.RepeatUntilSuccess

variable {H : Qudit} (M : Instrument H H (Fin 2))

/-- The measured operation, including any branch corrections before retrying. -/
def attempt : Command (Fin 2) Unit H :=
  .checkedGlobalMeasure (fun _ (_ : Fin 1) => ()) (fun _ _ => M) (fun i _ => i)

/-- The classical retry flag. -/
def retry (i : Fin 2) : Bool := decide (i = 1)

/-- The unbounded program, entered at store one. -/
def loop : Command (Fin 2) Unit H := .whileDo retry (attempt M)

/-- Initialize the retry flag so the command can follow any preceding command. -/
def run : Command (Fin 2) Unit H := .seq (.assign fun _ => 1) (loop M)

private theorem next_run (s : CQState (Fin 2) H) :
    (Configuration.mk (some (run M)) s).next = [⟨some (loop M), { s with store := 1 }⟩] := by
  change (run M).step s = _
  rw [run, Command.step_seq, Command.step_assign]
  rfl

/-- Each of the two one-step histories writes its own unnormalized branch. -/
theorem terminalOp_attempt (s : CQState (Fin 2) H) (i : Fin 2) :
    (Configuration.mk (some (attempt M)) s).terminalOp i = M.branch i s.op := by
  let c := Configuration.mk (some (attempt M)) s
  let out := measurementBranch M (fun i _ => i) s
  have hn : c.next = [⟨none, out 0⟩, ⟨none, out 1⟩] := by
    change (attempt M).step s = _
    unfold attempt
    rw [Command.step_checkedGlobalMeasure, measurementSuccessors_of_injective _ _ _ _
      (Function.injective_of_subsingleton _)]
    rfl
  change c.terminalOp i = _
  rw [Configuration.terminalOp, tsum_eq_single 1]
  · rw [show 1 = 0 + 1 from rfl, Configuration.terminalOpAt_succ, hn]
    fin_cases i <;>
      simp [Configuration.terminalOpAt, Configuration.frontier, out, measurementBranch]
  · rintro (_ | _ | n) h
    · simp [c, Configuration.terminalOpAt, Configuration.frontier]
    · exact (h rfl).elim
    · rw [Configuration.terminalOpAt_succ, hn]
      simp [Configuration.terminalOpAt, Configuration.frontier_succ_terminal]

variable {q : ℝ} {Φ : QuantumChannel H H}

/-- One attempt implements the desired channel or returns the data unchanged. -/
def Implements (Φ : QuantumChannel H H) (q : ℝ) : Prop :=
  (∀ A, M.branch 0 A = ((1 - q : ℝ) : ℂ) • Φ.toSuperoperator A) ∧
  (∀ A, M.branch 1 A = (q : ℂ) • A)

variable {M} (h : Implements M Φ q)

include h

/-- The operational kernel of the unbounded loop, on all operators. -/
theorem Implements.output (hq : q < 1) (i : Fin 2) :
    ((loop M).outputKernel.process 1 i).toSuperoperator =
      if i = 0 then Φ.toSuperoperator else 0 := by
  apply LinearMap.ext_on CStarAlgebra.span_nonneg
  intro A hA
  let s : CQState (Fin 2) H := ⟨1, A, LinearMap.nonneg_iff_isPositive.mp hA⟩
  let c := Configuration.mk (some (attempt M)) s
  let F := ((loop M).outputProcess 1 i).toSuperoperator
  have he : F A = (if i = 0 then M.branch 0 A else 0) + F (M.branch 1 A) := by
    change ((loop M).outputProcess s.store i).toSuperoperator s.op = _
    rw [Command.outputProcess_apply, loop, Configuration.terminalOp_whileDo, ite_eq_left (by rfl),
      tsum_fintype, Fin.sum_univ_two]
    apply congrArg₂ (· + ·)
    · rw [Configuration.terminalOp_whileDo,
        ite_eq_right (show retry (c.terminalState 0).store ≠ true from by
          change retry 0 ≠ true
          decide)]
      change (if (0 : Fin 2) = i then c.terminalOp 0 else 0) = _
      rw [terminalOp_attempt]
      fin_cases i <;> rfl
    · rw [← Command.outputProcess_apply]
      change F (c.terminalOp 1) = _
      rw [terminalOp_attempt]
  rw [h.1, h.2, map_smul] at he
  have hn : (1 : ℂ) - q ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hq.ne'
  apply smul_right_injective _ hn
  change ((1 : ℂ) - q) • F A = _
  rw [sub_smul, one_smul, sub_eq_iff_eq_add.mpr he]
  split <;> simp_all only [Complex.ofReal_sub, Complex.ofReal_one, ↓reduceIte,
    LinearMap.zero_apply, smul_zero]

/-- No trace is lost by the unbounded loop, including on subnormalized inputs. -/
theorem Implements.terminatingMass (hq : q < 1) (s : CQState (Fin 2) H) (hs : s.store = 1) :
    (Configuration.mk (some (loop M)) s).terminatingMass = s.mass := by
  rw [Configuration.terminatingMass_eq_tsum_trace_terminalOp, tsum_fintype, Fin.sum_univ_two]
  have he (i : Fin 2) : (Configuration.mk (some (loop M)) s).terminalOp i =
      (if i = 0 then Φ.toSuperoperator else 0) s.op := by
    rw [← Command.outputProcess_apply, hs, ← h.output hq]
    rfl
  simp only [he, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    LinearMap.zero_apply]
  rw [Φ.tracePreserving]
  simp only [Operator.trace, map_zero, Complex.zero_re, ENNReal.ofReal_zero, add_zero]
  exact ENNReal.ofReal_coe_nnreal (p := s.mass)

/-- Every retry contributes the same fraction of the incoming history weight. -/
theorem Implements.returnMass (hq : 0 ≤ q) (s : CQState (Fin 2) H) (_ : retry s.store = true) :
    (Configuration.mk (some (attempt M)) s).PostH
      ((Assertion.identity (H := H)).mand retry).toPositive = ENNReal.ofReal q * s.mass := by
  have hm : (Assertion.identity (H := H)).mand retry =
      (Assertion.identity (H := H)).mask (fun i : Fin 2 => i = 1) := by
    simp [Assertion.mand, retry]
  rw [hm, Configuration.PostH_mask_singleton, terminalOp_attempt, h.2]
  change ENNReal.ofReal (Operator.trace (1 * _)).re = _
  rw [one_mul, Operator.trace, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero,
    ENNReal.ofReal_mul hq]
  exact congrArg _ (ENNReal.ofReal_coe_nnreal (p := s.mass))

/-- The probability mass still active after a finite number of attempts. -/
theorem Implements.tail (hq : 0 ≤ q) (n : ℕ) (s : CQState (Fin 2) H) (hs : s.store = 1) :
    whileActiveMass retry (attempt M) n s = ENNReal.ofReal q ^ n * s.mass := by
  induction n with
  | zero => rw [whileActiveMass_zero, hs, ite_eq_left (by rfl), pow_zero, one_mul]
  | succ n ih => rw [whileActiveMass_succ_eq_of_return (h.returnMass hq), ih, pow_succ', mul_assoc]

/-- Exact expected attempt count, weighted by the input trace. -/
theorem Implements.expected (hq : 0 ≤ q) (s : CQState (Fin 2) H) (hs : s.store = 1) :
    expectedIterations retry (attempt M) s = s.mass / (1 - ENNReal.ofReal q) := by
  rw [expectedIterations_eq_of_return (h.returnMass hq), whileActiveMass_zero, hs,
    ite_eq_left (by rfl)]

/-- The initialized program always exits at zero with the specified channel. -/
theorem Implements.run_output (hq : q < 1) (j i : Fin 2) :
    ((run M).outputKernel.process j i).toSuperoperator =
      if i = 0 then Φ.toSuperoperator else 0 := by
  apply LinearMap.ext_on CStarAlgebra.span_nonneg
  intro A hA
  let s : CQState (Fin 2) H := ⟨j, A, LinearMap.nonneg_iff_isPositive.mp hA⟩
  change ((run M).outputProcess s.store i).toSuperoperator s.op = _
  rw [Command.outputProcess_apply, Configuration.terminalOp_singleton (next_run M s),
    ← Command.outputProcess_apply, ← h.output hq]
  rfl

/-- Resetting the flag makes the losslessness result independent of the initial store. -/
theorem Implements.lossless (hq : q < 1) : Lossless (run M) := by
  intro s
  rw [← Configuration.terminalWeight_mass, Configuration.terminalWeight_singleton (next_run M s),
    Configuration.terminalWeight_mass]
  exact h.terminatingMass hq { s with store := 1 } rfl

/-- Charge one flag reset and the price of every executed measurement, including retries. -/
theorem Implements.cost (hq : 0 ≤ q) (model : CostModel H) (s : CQState (Fin 2) H) :
    expectedCost model (run M) s =
      (model.assignmentCost + (model.measurementCost M : ℝ≥0∞) / (1 - ENNReal.ofReal q)) *
        s.mass := by
  have ha (t : CQState (Fin 2) H) (_ : retry t.store = true) :
      expectedCost model (attempt M) t = (model.measurementCost M : ℝ≥0∞) * t.mass := by
    rw [attempt, expectedCost_measure, dite_eq_left (Function.injective_of_subsingleton _)]
  rw [run, expectedCost_seq, Command.outputWeight,
    Configuration.terminalWeight_singleton (p := .assign (fun _ => 1))
      (s := s) (d := ⟨none, { s with store := 1 }⟩) rfl,
    Configuration.terminalWeight_eq_zero_add_sum_next, Configuration.terminalWeightAt_zero]
  change (model.assignmentCost : ℝ≥0∞) * s.mass +
    (expectedCost model (loop M) { s with store := 1 } + 0) = _
  rw [add_zero, loop, expectedCost_whileDo_eq_mul ha,
    h.expected hq _ rfl, add_mul, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
    mul_right_comm _ _ (1 - ENNReal.ofReal q)⁻¹]
  rfl

end QuantumProgram.RepeatUntilSuccess
