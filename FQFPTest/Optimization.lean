/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Circuit.CliffordT.Objective
import FQFP.QuantumProgram.Circuit.Parametric.Objective
import FQFP.QuantumProgram.Circuit.StraightLine.Approximate
import FQFP.QuantumProgram.Examples.Shor.Baseline
import FQFP.QuantumProgram.Examples.Shor.DoublingStages
import FQFP.QuantumProgram.Examples.Shor.FirstRound
import FQFP.QuantumProgram.Examples.Shor.Optimization.ControlledShift
import FQFP.QuantumProgram.Examples.Shor.Optimization.PackedMul
import FQFP.QuantumProgram.Examples.StoppingPower.UncomputeReplacement
import Lean.Data.Json.Parser

/-! # Acceptance and composition of certified circuit optimizations -/

-- Keep exact instruction sequences here so public interface tests can use module imports.
section CircuitRewrite

-- Expand X in the window [X, H] as H-Z-H, then cancel across both decomposition boundaries.
open QuantumProgram QuantumProgram.CliffordT

private abbrev H := Instruction.onWire .h (0 : Fin 1)
private abbrev X := Instruction.onWire .x (0 : Fin 1)
private abbrev Z := Instruction.onWire .z (0 : Fin 1)

private def expandX : StraightLine.ExactPairRule (Instruction.program (n := 1)) := fun g h =>
  if hit : g = X ∧ h = H then
    some ⟨[H, Z, H, H], by
      obtain ⟨rfl, rfl⟩ := hit
      have hx : denote [H, Z, H] = denote [X] := (denote_optimize [H, Z, H]).symm
      exact StraightLine.denote_replace Instruction.program hx [] [H]⟩
  else none

private def fuseSquares : StraightLine.ExactPairRule (Instruction.program (n := 1)) := fun g h =>
  if same : g = h then
    some ⟨g.squareReduction.val, by simpa only [← same] using g.squareReduction.property⟩
  else none

private def run (rule : StraightLine.ExactPairRule (Instruction.program (n := 1))) :=
  StraightLine.rewritePairs [rule] (fun _ _ => false)

private theorem denote_run (rule : StraightLine.ExactPairRule (Instruction.program (n := 1)))
    (xs : List (Instruction 1)) : denote (run rule xs) = denote xs :=
  StraightLine.denote_rewritePairs [rule] (by simp) xs

example (xs : List (Instruction 1)) : denote (run fuseSquares (run expandX xs)) = denote xs :=
  (denote_run _ _).trans (denote_run _ _)

example :
    let xs := [H, X, H]
    let expanded := run expandX xs
    let fused := run fuseSquares expanded
    expanded = [H, H, Z, H, H] ∧ fused = [Z] ∧
      (xs.length, expanded.length, fused.length) = (3, 5, 1) := ⟨rfl, rfl, rfl⟩

private abbrev cx : Instruction 2 := ⟨.cnot, Function.Embedding.refl _⟩
private abbrev controlGate (g : Gate 1) := Instruction.onWire g (0 : Fin 2)
private abbrev targetGate (g : Gate 1) := Instruction.onWire g (1 : Fin 2)

-- All three diagonal gates commute on the control.
example (g : Gate 1) (hg : g ∈ [.z, .s, .t]) :
    optimize [cx, controlGate g, cx] = [controlGate g] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

-- On the target, Z spreads to the control, while S and T block the CNOT search.
private theorem pair_eq_onWire {n : ℕ} (p : Gate 1) (r : Fin 2 ↪ Fin n) :
    [Instruction.mk p (Parametric.controlWire r), Instruction.mk p (Parametric.targetWire r)] =
      [Instruction.onWire p (r 0), Instruction.onWire p (r 1)] := by
  have place (w : Fin 1 ↪ Fin n) : Instruction.mk p w = Instruction.onWire p (w 0) := by
    apply congrArg (Instruction.mk p)
    ext i
    fin_cases i
    rfl
  rw [place (Parametric.controlWire r), place (Parametric.targetWire r)]
  rfl

example : optimize [cx, targetGate .z, cx] = [controlGate .z, targetGate .z] :=
  pair_eq_onWire .z cx.wires

example (g : Gate 1) (hg : g ∈ [.s, .t]) :
    optimize [cx, targetGate g, cx] = [cx, targetGate g, cx] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> rfl

example :
    let rev : Instruction 2 := ⟨.cnot, (Equiv.swap 0 1).toEmbedding⟩
    optimize [rev, controlGate .z, rev] = [targetGate .z, controlGate .z] ∧
      optimize [cx, targetGate .z, rev] = [cx, targetGate .z, rev] := by
  refine ⟨?_, rfl⟩
  exact pair_eq_onWire .z (Equiv.swap 0 1).toEmbedding

-- Square fusion exposes a triple for the next round within the same call.
example : optimize [cx, targetGate .s, targetGate .s, cx] =
    [controlGate .z, targetGate .z] :=
  pair_eq_onWire .z cx.wires

example :
    let y := Instruction.onWire .y (0 : Fin 1)
    optimize [H, X, y, y, H] = [Z] := rfl

example : optimize [cx, controlGate .x, cx] = [controlGate .x, targetGate .x] :=
  pair_eq_onWire .x cx.wires

example :
    let reversed : Instruction 2 := ⟨.cnot, (Equiv.swap 0 1).toEmbedding⟩
    let t₀ := controlGate .t
    let t₁ := targetGate .t
    optimize [t₀, reversed, t₀] = [t₀, reversed, t₀] ∧
      optimize [t₁, reversed, t₁] = [reversed, targetGate .s] := ⟨rfl, rfl⟩

-- The four T gates fuse across the CNOT, and the two resulting S gates fuse to Z.
example :
    let t := controlGate .t
    let s := controlGate .s
    let source := [t, cx] ++ [s] ++ [t]
    let expanded := [t, cx] ++ [t, t] ++ [t]
    let result := optimize expanded
    denote result = denote source ∧ result = [cx, controlGate .z] ∧
      (source.countP (Instruction.isGate .t), result.countP (Instruction.isGate .t)) = (2, 0) := by
  dsimp only
  refine ⟨(denote_optimize _).trans (denote_replace ?_ _ _), rfl, rfl⟩
  exact (controlGate .t).squareReduction.property.symm

-- A semantic family product and a cost-certified backend rule share the same matcher.
namespace QuantumProgram.Parametric

example :
    let r := Function.Embedding.refl (Fin 1)
    let rules : List (StraightLine.ExactPairRule (Instruction.program (n := 1))) :=
      [Instruction.phaseFamily.pairRule Instruction.exactPhaseProduct,
       StraightLine.PairRule.toExact
         (Instruction.hadamardFamily.pairRule Instruction.hadamardProduct)]
    StraightLine.rewritePairs rules Instruction.canPass
      [.h r, .phaseGate .halfPi r, .phaseGate .negHalfPi r, .h r] = [] := rfl

-- Seven instructions reduce to six, including the scalar phase, for every real parameter.
private abbrev leftWire : Fin 1 ↪ Fin 2 := Fin.castSuccEmb
private abbrev rightWire : Fin 1 ↪ Fin 2 := Fin.succEmb 1

private def eulerInput (r : Fin 1 ↪ Fin 2) (θ : ℝ) : List (Instruction 2) :=
  [.h r, .phase θ r, .h r, .phaseGate .halfPi r, .h r, .phaseGate .negHalfPi r]

example (φ θ : ℝ) :
    let start := (EulerWord.nil.scalar (.radians φ)).hadamard.phase (.radians θ)
    let w := (start.hadamard.phase .halfPi).hadamard.phase .negHalfPi
    optimize (.globalPhase φ :: eulerInput leftWire θ) = w.synthesize leftWire := rfl

-- The three zero-angle phases are ordinary real parameters. The Euler output still acts as −I.
example :
    let h := Instruction.h leftWire
    let p := Instruction.phase 0 leftWire
    let xs := [Instruction.globalPhase Real.pi, h, p, h, p, h, p, h]
    (optimize xs).length = 6 ∧ denote (optimize xs) = -1 := by
  refine ⟨rfl, ?_⟩
  rw [denote_optimize]
  have zero : (Instruction.phase 0 leftWire).program.toOperator = 1 := by
    change StraightLine.singleSiteLift (fun _ => Qudit.Qubit) leftWire
      (Qudit.Qubit.phaseShift 0) = 1
    rw [Qudit.Qubit.phaseShift_zero, map_one]
  simp only [StraightLine.denote_cons, StraightLine.denote_nil, one_mul, mul_one, zero,
    hadamard_mul_self, toOperator_globalPhase, Complex.exp_pi_mul_I, neg_one_smul]

-- Even inside a longer circuit, a six-gate tie keeps its original angles and instruction order.
example (θ : ℝ) :
    let xs := eulerInput leftWire θ ++ [.h rightWire]
    resynthesizeEuler xs = xs := rfl

-- A CNOT closes the pending run. Both neighboring runs are reduced independently.
example (φ θ : ℝ) :
    let xs := .globalPhase φ :: eulerInput leftWire θ
    let ys := .globalPhase φ :: eulerInput rightWire θ
    let cx := Instruction.cnot (Function.Embedding.refl (Fin 2))
    resynthesizeEuler (xs ++ cx :: ys) = resynthesizeEuler xs ++ cx :: resynthesizeEuler ys := rfl

end QuantumProgram.Parametric

end CircuitRewrite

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

namespace QuantumProgram.CliffordT

-- This backend prices a reversed CNOT above the complete five-gate input.
#guard
  let r := Function.Embedding.refl (Fin 2)
  let a := Instruction.onWire .h (0 : Fin 2)
  let b := Instruction.onWire .h (1 : Fin 2)
  let xs := [a, b, Instruction.mk .cnot r, b, a]
  let rev := Instruction.mk .cnot (Parametric.reverseWires r)
  let price := fun g => if g = rev then 10 else 1
  let checked := optimizePass.withCost (weightedCost price) RefinesCost.refl
  optimize xs == [rev] && checked.run xs == xs

-- A new CNOT on wires 0 and 2 releases the surrounding Hadamards on wire 1.
example :
    let a : Instruction 3 := ⟨.cnot, Parametric.cnotWires 0 1 (by decide)⟩
    let b : Instruction 3 := ⟨.cnot, Parametric.cnotWires 1 2 (by decide)⟩
    let c : Instruction 3 := ⟨.cnot, Parametric.cnotWires 0 2 (by decide)⟩
    let h := Instruction.onWire .h (1 : Fin 3)
    optimize [h, a, b, a, b, h] = [c] := rfl

-- Each side of the CNOT admits either order, even with an unrelated instruction.
example :
    let r := Parametric.cnotWires (0 : Fin 3) 1 (by decide)
    let a := Instruction.onWire .h (0 : Fin 3)
    let b := Instruction.onWire .h (1 : Fin 3)
    let x := Instruction.onWire .x (2 : Fin 3)
    let c := Instruction.mk .cnot r
    let d := Instruction.mk .cnot (Parametric.reverseWires r)
    optimize [a, b, c, a, b] = [d] ∧ optimize [b, a, x, c, b, a] = [x, d] := ⟨rfl, rfl⟩

-- A separate wire may interrupt a triple. A Y on the same wire blocks it.
example :
    let h := Instruction.onWire .h (0 : Fin 2)
    let x := Instruction.onWire .x (0 : Fin 2)
    let y := Instruction.onWire .y (0 : Fin 2)
    let other := Instruction.onWire .x (1 : Fin 2)
    optimize [h, x, other, h] = [other, .onWire .z 0] ∧
      optimize [h, x, y, h] = [h, x, y, h] := ⟨rfl, rfl⟩

-- Exchanging two controls is safe, exchanging a control and the target is not.
example :
    let r := Parametric.cnotWires (0 : Fin 3) 1 (by decide)
    let s := Instruction.mk .swap r
    let t := Instruction.mk .toffoli (Function.Embedding.refl (Fin 3))
    let u := Instruction.mk .toffoli (Equiv.swap (1 : Fin 3) 2).toEmbedding
    optimize [s, ⟨.swap, Parametric.reverseWires r⟩] = [] ∧
      optimize [t, ⟨.toffoli, reverseControls (Function.Embedding.refl _)⟩] = [] ∧
      optimize [t, u] = [t, u] := ⟨rfl, rfl, rfl⟩

-- Conjugating a Pauli product removes its copy on one of the wires.
#guard
  let r := Function.Embedding.refl (Fin 2)
  let c := Instruction.mk .cnot r
  let x := Instruction.onWire .x (0 : Fin 2)
  let z := Instruction.onWire .z (1 : Fin 2)
  optimize [c, x, .onWire .x 1, c] == [x] &&
    optimize [c, .onWire .z 0, z, c] == [z]

-- Equal parities accumulated on opposite wires expose T² = S and S² = Z.
private def opposite (g : Gate 1) : List (Instruction 2) :=
  let r := Parametric.cnotWires (0 : Fin 2) 1 (by decide)
  let a := Instruction.mk .cnot r
  let b := Instruction.mk .cnot (Parametric.reverseWires r)
  [a, .onWire g 1, a, b, .onWire g 0, b]

#guard
  let gs := opposite .t
  let ys := optimizeBy (fun xs => toLex (tCount xs, xs.length)) gs
  (optimize gs).length == 6 && tCount ys == 0 && ys.length == 3

-- Compact an unsorted subregister. The global register is larger than the search budget.
#guard
  let r := Parametric.cnotWires (6 : Fin 9) 2 (by decide)
  let gs := (opposite .s).map (Instruction.reindex r)
  (optimize gs).length == 6 && (Tableau.resynthesize gs).length == 2 &&
    Tableau.resynthesize gs { maxWires := 1 } == gs &&
    (optimizeBy List.length gs).length == 2

-- Conjugation by H sends Y to -Y. Equal signed generator images do not certify the scalar.
#guard
  let h := Instruction.onWire .h (0 : Fin 1)
  let y := Instruction.onWire .y (0 : Fin 1)
  let s := Instruction.onWire .s (0 : Fin 1)
  let gs := [h, y, h]
  !Exact.check gs [y] && Tableau.resynthesize gs == gs &&
    !Exact.check [s, h, s, h, s, h] [] && Exact.check [h, h] []

-- A T barrier separates two Clifford runs. Limits can also disable matrix checks.
#guard
  let gs := opposite .s
  let t := Instruction.onWire .t (0 : Fin 2)
  let both := gs ++ [t] ++ gs
  let ys := Tableau.resynthesize both
  ys.length == 5 && tCount ys == 1 &&
    Tableau.resynthesize both { maxPathBits := 3 } == both &&
    Tableau.resynthesize both { maxGates := 5 } == both &&
    !Exact.check [t] [t]

-- A SWAP and its three-CNOT implementation agree on every basis vector.
#guard
  let r := Parametric.cnotWires (1 : Fin 2) 0 (by decide)
  let a := Instruction.mk .cnot r
  Exact.check [⟨.swap, r⟩] [a, ⟨.cnot, Parametric.reverseWires r⟩, a]

-- Zero-duration Clifford instructions still synchronize all touched wires.
#guard
  let a := Instruction.mk .cnot (Parametric.cnotWires (0 : Fin 2) 1 (by decide))
  let p := Instruction.onWire .t (0 : Fin 2)
  let q := Instruction.onWire .t (1 : Fin 2)
  let xs := [p, a, q]
  tDepth xs == 2 && tDepth [p, q] == 1 && tDepth [p, p] == 2 &&
    tDepth (optimizeBy tDepth xs) == 1 &&
    tDepth ((optimizeBoundedPass tDepth).run [q, a, p]) == 1 &&
    optimizeBy (fun _ => 0) xs == xs

-- Moving around a cube of parities returns to the first mask. Collecting its T phases
-- is profitable only when the caller permits a longer circuit.
private def trade : List (Instruction 4) :=
  let t := Instruction.onWire .t 3
  let a := Instruction.mk .cnot (Parametric.cnotWires 0 3 (by decide))
  let b := Instruction.mk .cnot (Parametric.cnotWires 1 3 (by decide))
  let c := Instruction.mk .cnot (Parametric.cnotWires 2 3 (by decide))
  [t, a, t, b, t, c, t, a, t, b, t, c, t]

#guard
  let ys := optimizeBy tCount trade
  (trade.length, tCount trade) == (13, 7) && (ys.length, tCount ys) == (18, 5) &&
    (optimizeBoundedPass tCount).run trade == trade

example {n : ℕ} (gs : List (Instruction n)) :
    let ys := (optimizeBoundedPass tDepth).run gs
    denote ys = denote gs ∧ ys.length ≤ gs.length ∧ tCount ys ≤ tCount gs ∧
      tDepth ys ≤ tDepth gs := by
  obtain ⟨h, d⟩ := (optimizeBoundedPass tDepth).sound gs
  exact ⟨h.denote_eq, h.length_le, h.countP_le, d⟩

end QuantumProgram.CliffordT

namespace QuantumProgram.Parametric

private abbrev edge : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
private abbrev spare : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, Function.injective_of_subsingleton _⟩

-- Real angles retain the same representation through a parameterized circuit builder.
private def realPhase (a : ℝ) : Instruction 3 := .phase a spare

-- A single symbolic full turn disappears and exposes the two surrounding Hadamards.
example :
    let zero := Instruction.phaseGate (.sum .halfPi .negHalfPi) spare
    optimize [zero] = [] ∧ optimize [.h spare, zero, .h spare] = [] := ⟨rfl, rfl⟩

-- Two target quarter turns first fuse into Z, exposing the conjugation in the same scan.
example :
    let s := Instruction.phaseGate .halfPi (targetWire edge)
    let z := Instruction.phaseGate (.sum .halfPi .halfPi)
    optimize [.cnot edge, s, s, .cnot edge] = [z (controlWire edge), z (targetWire edge)] := rfl

-- A negative half turn also gives Z; reversed CNOT operands block the contraction.
example :
    let z := Instruction.phaseGate (.sum .negHalfPi .negHalfPi)
    let t := z (targetWire edge)
    optimize [.cnot edge, t, .cnot edge] = [z (controlWire edge), t] ∧
      optimize [.cnot edge, t, .cnot (reverseWires edge)] =
        [.cnot edge, t, .cnot (reverseWires edge)] := ⟨rfl, rfl⟩

example : optimize [.phase (Real.pi / 2) spare, .phase (-Real.pi / 2) spare] =
    optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)] := rfl

example : (optimize [realPhase (Real.pi / 2), realPhase (-Real.pi / 2)]).length = 1 := rfl

-- Both signed orders cancel even with a commuting CNOT between them.
example :
    let p := Instruction.phaseGate .halfPi (controlWire edge)
    let q := Instruction.phaseGate .negHalfPi (controlWire edge)
    optimize [p, .cnot edge, q] = [.cnot edge] ∧ optimize [q, p] = [] := ⟨rfl, rfl⟩

-- Four quarter turns cancel. Nested signed sums normalize to the same representative.
example :
    let p := Instruction.phaseGate .halfPi spare
    let q := Instruction.phaseGate .negHalfPi spare
    let half := Instruction.phaseGate (.sum .halfPi .halfPi) spare
    optimize [p, p, p, p] = [] ∧ optimize [q, q, q] = [p] ∧
      optimize [half, half] = [] ∧ optimize [q, q] = [half] := ⟨rfl, rfl, rfl, rfl⟩

-- A real-valued leaf keeps the mixed expression exact, even inside a nested sum.
example (θ : ℝ) :
    let a := PhaseAngle.sum .halfPi (.radians θ)
    optimize [.phaseGate a spare, .phaseGate .negHalfPi spare] =
      [.phaseGate (.sum a .negHalfPi) spare] := rfl

-- The same angles on distinct wires do not cancel.
example :
    let xs := [Instruction.phaseGate .halfPi spare, .phaseGate .negHalfPi (controlWire edge)]
    optimize xs = xs := rfl

-- Commuting pairs cancel; elimination also shortens conjugations along a three-wire chain.
example :
    let a := Instruction.cnot edge
    let b := Instruction.cnot (cnotWires (0 : Fin 3) 2 (by decide))
    let c := Instruction.cnot (cnotWires (2 : Fin 3) 1 (by decide))
    let d := Instruction.cnot (cnotWires (1 : Fin 3) 2 (by decide))
    optimize [a, b, a] = [b] ∧ optimize [a, c, a] = [c] ∧
      optimize [a, d, a] = [d, b] ∧ optimize [d, a, d] = [b, a] := by
  have he : edge = cnotWires 0 1 (by decide) := by ext i; fin_cases i <;> rfl
  rw [he]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Opposite CNOT directions compute the same input parity on different wires.
private def parityPair (a b : PhaseAngle) : List (Instruction 3) :=
  let forward := Instruction.cnot edge
  let backward := Instruction.cnot (reverseWires edge)
  [forward, .phaseGate a (targetWire edge), forward,
    backward, .phaseGate b (controlWire edge), backward]

example (a b : ℝ) :
    let xs := parityPair (.radians a) (.radians b)
    let backward := Instruction.cnot (cnotWires (1 : Fin 3) 0 (by decide))
    let pivot : Fin 1 ↪ Fin 3 := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
    optimize xs = [backward, .phase (a + b) pivot, backward] ∧
      (xs.length, cnotCount xs) = (6, 4) ∧
      ((optimize xs).length, cnotCount (optimize xs)) = (3, 2) := by
  dsimp only
  exact ⟨by rfl', rfl, by rfl'⟩

-- A zero coefficient erases its entire gadget, leaving the nonidentity output map.
example :
    let cx := Instruction.cnot (cnotWires (2 : Fin 3) 1 (by decide))
    optimize (parityPair .halfPi .negHalfPi ++ [cx]) = [cx] := rfl

-- Both mixed blocks disappear independently around a Hadamard and a scalar.
example (a : ℝ) :
    let xs := parityPair .halfPi .negHalfPi
    let middle := [Instruction.h spare, .globalPhase a]
    PhasePolynomial.resynthesizeBlocks (xs ++ middle ++ xs) = middle := rfl

-- A shorter synthesis that would spend three CNOTs in place of one is rejected.
example (a : ℝ) :
    let p := Instruction.phase a (targetWire edge)
    let xs := [Instruction.cnot edge, p, p, p, p]
    (PhasePolynomial.candidate xs).map (fun ys => (ys.length, cnotCount ys)) = some (4, 3) ∧
      PhasePolynomial.resynthesizeBlock xs = xs := ⟨by rfl', by rfl'⟩

-- A noncommuting commutator on a three-wire chain is a single remote CNOT.
example :
    let a := Instruction.cnot (cnotWires (0 : Fin 3) 1 (by decide))
    let b := Instruction.cnot (cnotWires (1 : Fin 3) 2 (by decide))
    let c := Instruction.cnot (cnotWires (0 : Fin 3) 2 (by decide))
    optimize [a, b, a, b] = [c] := rfl

section

-- A local width-three law takes precedence only at that width and within this section.
@[local gate_family_law high] private def keepCnotPair :
    (Instruction.cnotFamily (n := 3)).Product Instruction.program Instruction.isCnot :=
  fun _ _ _ => ⟨_, .refl _⟩

example : optimize [.cnot edge, .cnot edge] = [.cnot edge, .cnot edge] := rfl

example (xs : List (Instruction 3)) : denote (optimize xs) = denote xs := denote_optimize xs

example : let r := Function.Embedding.refl (Fin 2)
    optimize [.cnot r, .cnot r] = [] := rfl

end

example : optimize [.cnot edge, .cnot edge] = [] := rfl

-- On overlapping rules, the first success decides whether this CNOT pair is kept or cancelled.
example :
    let keep : StraightLine.PairRule Instruction.program (Instruction.isCnot (n := 3)) :=
      fun g h => some ⟨[g, h], .refl _⟩
    let xs := [Instruction.cnot edge, .cnot edge]
    optimizeWith (keep :: Instruction.pairRules) xs = xs ∧
      optimizeWith (Instruction.pairRules ++ [keep]) xs = [] := ⟨rfl, rfl⟩

-- The scalar family also fuses on an empty register.
example (a b : ℝ) : optimize [Instruction.globalPhase (n := 0) a, .globalPhase b] =
    [.globalPhase (a + b)] := rfl

-- The CZ circuit shrinks from five gates to three and saves exactly one CNOT.
example :
    let xs : List (Instruction 3) :=
      [.phaseGate .halfPi (controlWire edge), .phaseGate .halfPi (targetWire edge),
        .cnot edge, .phaseGate .negHalfPi (targetWire edge), .cnot edge]
    optimize xs = [.h (targetWire edge), .cnot edge, .h (targetWire edge)] ∧
      (xs.length, cnotCount xs) = (5, 2) ∧
      ((optimize xs).length, cnotCount (optimize xs)) = (3, 1) :=
  ⟨rfl, rfl, rfl⟩

-- An arbitrary middle angle does not qualify as a negative quarter turn.
example (a : ℝ) :
    let xs := [Instruction.phaseGate .halfPi (controlWire edge),
      .phaseGate .halfPi (targetWire edge), .cnot edge, .phase a (targetWire edge), .cnot edge]
    optimize xs = xs := rfl

-- All three pair rules fire across a spectator wire. The two CNOTs keep their operand order.
example (a b c : ℝ) :
    optimize [.h (controlWire edge), .phase a spare, .h (controlWire edge), .cnot edge,
      .phase b spare, .cnot edge, .phase c spare] = [.phase (a + (b + c)) spare] := by
  rfl

-- The phase scan can also pass the CNOT in order to fuse two control phases.
example (a b : ℝ) :
    optimize [.phase a (controlWire edge), .cnot edge, .phase b (controlWire edge)] =
      [.cnot edge, .phase (a + b) (controlWire edge)] := by
  rfl

-- The shared target blocks the search, even though another identical CNOT follows it.
example (a : ℝ) :
    let xs := [Instruction.cnot edge, .phase a (targetWire edge), .cnot edge]
    optimize xs = xs := by
  rfl

example (a b : ℝ) :
    let xs := [Instruction.phase a (targetWire edge), .cnot edge, .phase b (targetWire edge)]
    optimize xs = xs := by
  rfl

example : optimize [.cnot edge, .cnot (reverseWires edge)] =
    [.cnot edge, .cnot (reverseWires edge)] := by
  rfl

-- Resynthesis and the commuting scan cooperate in a single call.
example :
    let r := cnotWires (0 : Fin 3) 1 (by decide)
    let a := Instruction.cnot r
    let b := Instruction.cnot (cnotWires (1 : Fin 3) 2 (by decide))
    let x := Instruction.h (controlWire r)
    let y := Instruction.h (targetWire r)
    optimize [y, a, b, a, b, y] = [.cnot (cnotWires 0 2 (by decide))] ∧
      optimize [x, y, a, x, y] = [.cnot (reverseWires r)] := ⟨rfl, rfl⟩

-- Check cancellation at non-quarter-turn angles and preservation of nontrivial scalar phases.
#guard (optimize (n := 0) [.scalarGate (.piMul (-2))]).isEmpty
#guard !(optimize (n := 0) [.scalarGate (.piMul (1 / 3))]).isEmpty
#guard
  let w := Function.Embedding.refl (Fin 1)
  (optimize [.phaseGate (.piMul (1 / 3)) w, .phaseGate (.piMul (-1 / 3)) w]).isEmpty

-- A disjoint Hadamard can interrupt the CZ phase template.
#guard
  let r := cnotWires (0 : Fin 3) 1 (by decide)
  let t := targetWire r
  let h := Instruction.h (targetWire (cnotWires (0 : Fin 3) 2 (by decide)))
  match optimize [.phaseGate .halfPi (controlWire r), h, .phaseGate .halfPi t, .cnot r,
    .phaseGate .negHalfPi t, .cnot r] with
  | [.h w, .h u, .cnot s, .h v] => decide (w 0 = 2 ∧ u = t ∧ s = r ∧ v = t)
  | _ => false

-- The common control b is not on the boundary of the two star networks.
#guard
  let a := Instruction.cnot (cnotWires (1 : Fin 4) 0 (by decide))
  let b := Instruction.cnot (cnotWires (2 : Fin 4) 0 (by decide))
  let c := Instruction.cnot (cnotWires (3 : Fin 4) 0 (by decide))
  let w : Fin 1 ↪ Fin 4 := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
  let p := Instruction.phaseGate .halfPi w
  let gs := [a, b, p, b, a, c, b, p, b, c]
  let old := (PhasePolynomial.candidate gs).getD []
  let shared := PhasePolynomial.resynthesizeBlock gs
  cnotCount old == 8 && cnotCount shared == 6 && shared.length == 8 &&
    cnotCount (optimizeBy cnotCount gs) == 6

-- Prioritizing the CNOT allows both phases to share a layer, with all budgets protected.
#guard
  let r := cnotWires (0 : Fin 2) 1 (by decide)
  let gs := [Instruction.phaseGate .halfPi (controlWire r), .cnot r,
    .phaseGate .halfPi (targetWire r)]
  let score := depth Instruction.operands
  let ys := (optimizeBoundedPass score).run gs
  score gs == 3 && score ys == 2 && cnotCount ys == 1

end QuantumProgram.Parametric

open QuantumProgram.StoppingPower QuantumProgram.StoppingPower.TemporaryAnd QuantumProgram.CliffordT

example : Circuit.count (.ofList (inverseBlock computeGates)) .t = 4 ∧
    uncomputeReplacement.circuit.count .t = 0 := by decide

section ShorFirstRound

open QuantumProgram.Shor

-- Use the same JSON boundary as the CLI.
private def checkFixture (edit : FirstRound → FirstRound) : Option (List Nat) := do
  let raw ← (Lean.Json.parse (include_str "../tools/shor/first-round-15.json")).toOption
  let r ← (Lean.fromJson? (α := FirstRound) raw).toOption
  let ts ← (edit r).check
  return ts.map (fun t => t.val + 1)

#guard checkFixture id == some [1, 3]
#guard roundMultiplier 15 2 1 == 4

private def changeGates (f : List RawGate → List RawGate) (r : FirstRound) : FirstRound :=
  { r with cycle := { r.cycle with gates := f r.cycle.gates } }

-- Independent-target gates can commute. Equal length with one wrong wire must fail.
#guard checkFixture (changeGates List.reverse) == some [3, 1]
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

section ShorControlledShift

open QuantumProgram.Shor

private def shiftPair : NativeGate.ShiftPair 6 := ⟨1, 2, 3, 4, 5⟩

private def stagedShift : List (NativeGate 6) :=
  [.cswap 0 1 4 (by decide) (by decide) (by decide),
   .cswap 0 2 5 (by decide) (by decide) (by decide),
   .cswap 0 4 2 (by decide) (by decide) (by decide),
   .cswap 0 5 3 (by decide) (by decide) (by decide)]

-- A zero destination permits the direct shift. Allowing wire 3 to contain data invalidates it.
#guard ((shiftPair.pass 2 4).run stagedShift).length == 2
#guard ((shiftPair.pass 3 4).run stagedShift).length == 4
#guard ((shiftPair.pass 2 2).run stagedShift).length == 4

end ShorControlledShift

section ShorResidues

open QuantumProgram.Shor NativeGate

-- With residues 0,1,2, the work bits cannot both be set. Wire 3 starts clean.
private def idleSwap : List (NativeGate 4) :=
  [.cswap 1 2 3 (by decide) (by decide) (by decide)]

#guard ((checkReplacement 3 (fun _ => [])).run idleSwap).isEmpty
#guard ((checkReplacement 4 (fun _ => [])).run idleSwap).length == 1
-- Dirty only the scratch wire on the enabled branch. The candidate must be rejected.
#guard ((checkReplacement 3 (fun _ => [.cnot 0 3 (by decide)])).run
  ([] : List (NativeGate 4))).isEmpty

example : outputs idleSwap 6 = outputs ([] : List (NativeGate 4)) 6 :=
  Packed.outputs_eq (by decide +kernel)

#guard Packed.checksMul idleSwap 3 1
#guard !Packed.checksMul idleSwap 3 2
#guard !Packed.checksMul (idleSwap ++ [.x 3]) 3 1

end ShorResidues

section ShorMeasured

open QuantumProgram.Shor.Baseline

-- One live lane with both AND inputs set. The erased value has to match its correction.
private def bothHigh : ℕ := toggle (toggle 0 1 1) 2 1

#guard step 1 bothHigh [1, 2, 3] == some (toggle bothHigh 3 1)
#guard step 1 (toggle bothHigh 3 1) [32, 3, 1, 2] == some bothHigh
#guard step 1 (toggle bothHigh 3 1) [32, 3, 0, 2] == none
#guard step 1 (toggle bothHigh 3 1) [1, 2, 3] == none
#guard step 1 bothHigh [31, 3, 1, 2] == some bothHigh
#guard step 1 bothHigh [31, 3, 2] == none

end ShorMeasured
