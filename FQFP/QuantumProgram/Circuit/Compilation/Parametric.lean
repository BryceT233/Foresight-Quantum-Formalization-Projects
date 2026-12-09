/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Optimize
public import FQFP.QuantumProgram.Circuit.Compilation.StraightLine

/-!
# Compilation of parameterized circuits

Compiled circuits act by the unitary channel induced by their list operator.
-/

@[expose] public section

open Qudit

namespace QuantumProgram.Parametric

variable {n : ℕ}

/-- Compile a parameterized gate list while threading any classical store. -/
noncomputable def compile {Store : Type*} (xs : List (Instruction n)) :
    Command Store (Fin n) (qubitMemory n) :=
  (DynamicCircuit.ofList (Measurement := RegisterReadout Store (fun _ => Qubit))
    (operands := Instruction.operands) xs).compile Instruction.localProgram (fun _ I => I)

/-- Exact parameterized rewrites preserve compiled terminal outputs at every input. -/
theorem outputKernel_compile_eq_of_denote_eq {Store : Type*} [DecidableEq Store]
    {xs ys : List (Instruction n)} (h : denote xs = denote ys) :
    (compile (Store := Store) xs).outputKernel = (compile (Store := Store) ys).outputKernel :=
  StraightLine.outputKernel_compile_eq_of_denote_eq (D := fun _ => Qubit)
    (operands := Instruction.operands) Instruction.localProgram (fun _ I => I) h

/-- Removing a global phase gate anywhere in the list preserves the compiled output kernel. -/
theorem outputKernel_compile_remove_globalPhase {Store : Type*} [DecidableEq Store]
    (θ : ℝ) (pre post : List (Instruction n)) :
    (compile (Store := Store) (pre ++ [.globalPhase θ] ++ post)).outputKernel =
      (compile (Store := Store) (pre ++ post)).outputKernel := by
  refine StraightLine.outputKernel_compile_eq_of_denote_eq_smul (D := fun _ => Qubit)
    (operands := Instruction.operands) Instruction.localProgram (fun _ I => I)
    (Complex.norm_exp_ofReal_mul_I θ) ?_
  have hphase : denote [.globalPhase θ] =
      Complex.exp ((θ : ℂ) * Complex.I) • denote ([] : List (Instruction n)) := by
    simpa only [denote, StraightLine.denote_singleton, StraightLine.denote_nil] using
      (toOperator_globalPhase (n := n) θ)
  simpa only [List.append_nil] using
    StraightLine.denote_replace_smul Instruction.program hphase pre post

/-- Compiling an optimized circuit preserves the output kernel for any classical store. -/
theorem outputKernel_compile_optimize {Store : Type*} [DecidableEq Store]
    (xs : List (Instruction n)) {rules : PairRules n} :
    (compile (Store := Store) (optimize xs rules)).outputKernel = (compile xs).outputKernel :=
  outputKernel_compile_eq_of_denote_eq (denote_optimize xs (rules := rules))

end QuantumProgram.Parametric
