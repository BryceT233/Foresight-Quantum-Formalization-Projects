/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.Parametric.Optimize
import FQFP.QuantumProgram.Circuit.StraightLine.Approximate
import FQFP.QuantumProgram.Examples.Shor.DoublingStages
import FQFP.QuantumProgram.Examples.Shor.FirstRound
import FQFP.QuantumProgram.Examples.StoppingPower.UncomputeReplacement
import Lean.Data.Json.Parser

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

section ShorFirstRound

open QuantumProgram.Shor

-- Use the same JSON boundary as the CLI. This fixture comes from the legal 11-bit compiler.
private def checkFixture (edit : FirstRound → FirstRound) : Option (List Nat) := do
  let raw ← (Lean.Json.parse (include_str "../tools/shor/first-round-1159.json")).toOption
  let r ← (Lean.fromJson? (α := FirstRound) raw).toOption
  let ts ← (edit r).check
  return ts.map (fun t => t.val + 1)

#guard checkFixture id == some [1, 2, 3, 5, 6, 7]
#guard roundMultiplier 1159 2 13 == 118

private def changeGates (f : List RawGate → List RawGate) (r : FirstRound) : FirstRound :=
  { r with cycle := { r.cycle with gates := f r.cycle.gates } }

-- Independent-target gates can commute. Equal length with one wrong wire must fail.
#guard checkFixture (changeGates List.reverse) == some [7, 6, 5, 3, 2, 1]
#guard (checkFixture (changeGates fun gs => ⟨"CNOT", [0, 4]⟩ :: gs.tail)).isNone
#guard (checkFixture (changeGates fun gs => ⟨"X", [1]⟩ :: gs.tail)).isNone
#guard (checkFixture (changeGates fun gs => ⟨"CNOT", [1, 0]⟩ :: gs.tail)).isNone
#guard (checkFixture (changeGates fun gs => gs ++ gs)).isNone
#guard (checkFixture fun r => { r with workWires := r.workWires.reverse }).isNone
#guard (checkFixture fun r => { r with cycle := { r.cycle with roundIndex := 1 } }).isNone
#guard (checkFixture fun r => { r with m := 22 }).isNone

-- With N=15, the fourth power of 2 is 1. Its valid preparation has no targets.
#guard checkFixture (fun r => { r with
  N := 15, workWidth := 4, numQubits := 5,
  workWires := [1, 2, 3, 4], m := 3, cycle := ⟨0, 2, []⟩ }) == some []

end ShorFirstRound

section ShorModularDoubling

open QuantumProgram.Shor

-- Quote the parsed input as data so the kernel can reduce the checker on the actual gate list.
deriving instance Lean.ToExpr for RawGate
deriving instance Lean.ToExpr for RawCycle
deriving instance Lean.ToExpr for CycleSlice

private def doublingSlice : CycleSlice := by_elab
  let src := include_str "../tools/shor/doubling-15.json"
  let .ok r := Lean.Json.parse src >>= Lean.fromJson? (α := CycleSlice)
    | throwError "could not read modular-doubling fixture"
  return Lean.toExpr r

-- A closed acceptance proof for all 30 inputs of the emitted 82-gate circuit.
private theorem doublingAccepted : doublingSlice.checkDoubling.isSome := by decide +kernel

example (b : Bool) (x : Fin doublingSlice.N) :
    let gs := doublingSlice.checkDoubling.get doublingAccepted
    NativeGate.unitary gs (NativeGate.wordBasis (residueWord doublingSlice.numQubits b x)) =
      NativeGate.wordBasis
        (residueWord doublingSlice.numQubits b (if b then 2 * x.val % doublingSlice.N else x)) :=
  CycleSlice.checkDoubling_basis (Option.some_get doublingAccepted).symm b x

private def doublingWith (f : List RawGate → List RawGate) : CycleSlice :=
  { doublingSlice with cycle := { doublingSlice.cycle with gates := f doublingSlice.cycle.gates } }

-- Two extra X gates on idle scratch cancel exactly.
#guard (doublingWith fun gs => ⟨"X", [13]⟩ :: ⟨"X", [13]⟩ :: gs).checkDoubling.isSome
-- Redirect only the final flag update to scratch. Control and residue still look correct.
#guard (doublingWith fun gs => gs.set 80 ⟨"CNOT", [10, 11]⟩).checkDoubling.isNone
#guard (doublingWith fun gs => gs.set 0 ⟨"CSWAP", [0, 1, 1]⟩).checkDoubling.isNone
#guard (doublingWith fun gs => gs.set 0 ⟨"CSWAP", [0, 1, 14]⟩).checkDoubling.isNone
#guard ({ doublingSlice with a := 7 }).checkDoubling.isNone

-- Cuts recorded at the reference compiler's carry, subtract and uncompute calls.
private def stagesPass : Bool := Id.run do
  let gs := doublingSlice.checkDoubling.get doublingAccepted
  return checksStage (gs.take 4) 15 9 .input .shifted &&
    checksStage ((gs.drop 4).take 47) 15 9 .shifted .compared &&
    checksStage ((gs.drop 51).take 28) 15 9 .compared .reduced &&
    checksStage (gs.drop 79) 15 9 .reduced .output

#guard stagesPass

end ShorModularDoubling
