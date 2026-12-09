/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.Parametric.Optimize
import FQFP.QuantumProgram.Circuit.StraightLine.Approximate
import FQFP.QuantumProgram.Examples.StoppingPower.UncomputeReplacement

/-! # Acceptance and composition of certified circuit optimizations -/

open QuantumProgram QuantumProgram.StraightLine

private def wire (i : Fin 2) : (k : ℕ) × (Fin k ↪ Fin 2) :=
  ⟨1, ⟨fun _ => i, Function.injective_of_subsingleton _⟩⟩

-- Both isolated pairs have depth two. Their depths differ when followed by a gate on wire one.
private def moveToOne : Pass (List (Fin 2)) (fun ys xs => ys.length = xs.length) :=
  ⟨List.map (fun _ => 1), fun _ => List.length_map _⟩

example : (moveToOne.withDepth wire (fun _ => rfl)).run [0, 0] = [1, 1] := by decide
example : (moveToOne.withDepth wire (fun _ => rfl)).run [0, 0, 1] = [0, 0, 1] := by decide

section Budget

variable {H : Qudit} {act : Bool → UnitaryProgram H}

-- Only true gates may be omitted. Each omission has an independently supplied error bound.
private def dropTrue (h : Within act 1 [] [true]) (g : Bool) (tail : List Bool) :
    Option (Approximation act (g :: tail)) :=
  match g with
  | false => none
  | true => some ⟨tail, 1, by simpa using h.inContext [] tail⟩

example (h : Within act 1 [] [true]) :
    (optimizeApproxRules (dropTrue h) 1 [true, false, true]).val.gates = [true, false] := by
  norm_num [optimizeApproxRules, dropTrue, Approximation.exactResult, Approximation.andThen]

example (h : Within act 1 [] [true]) :
    (optimizeApproxRules (dropTrue h) 0 [true]).val.gates = [true] := by
  norm_num [optimizeApproxRules, dropTrue, Approximation.exactResult, Approximation.andThen]

example (h : Within act 1 [] [true]) :
    (optimizeApproxRules (dropTrue h) 2 [true, false, true]).val.used = 2 := by
  norm_num [optimizeApproxRules, dropTrue, Approximation.exactResult, Approximation.andThen]

-- A candidate generated under a larger budget is rejected by a stricter caller.
example (h : Within act 1 [] [true]) :
    (optimizeApprox (fun xs => (optimizeApproxRules (dropTrue h) 1 xs).val) 0 [true]).val.gates =
      [true] := by
  norm_num [optimizeApprox, optimizeApproxRules, dropTrue, Approximation.exactResult,
    Approximation.andThen]

end Budget

-- A single pass carries both guarantees even if the candidate is only approximately correct.
example {H : Qudit} {act : Fin 2 → UnitaryProgram H} (f : ∀ xs, Approximation act xs) (ε : ℚ≥0) :
    Pass (List (Fin 2)) (fun ys xs => Within act ε ys xs ∧ depth wire ys ≤ depth wire xs) :=
  (approximatePass f ε).withDepth wire (fun _ => (Within.of_exact rfl).mono zero_le)

example {n : ℕ} {xs : List (Parametric.Instruction n)}
    (a : Approximation Parametric.Instruction.program xs) :
    (a.postprocess ((Parametric.optimizePass (n := n)).weaken (fun h => h.denote_eq))).used =
      a.used := rfl

open QuantumProgram.StoppingPower QuantumProgram.StoppingPower.TemporaryAnd QuantumProgram.CliffordT

example : Circuit.count (.ofList (inverseBlock computeGates)) .t = 4 ∧
    uncomputeReplacement.circuit.count .t = 0 := by decide
