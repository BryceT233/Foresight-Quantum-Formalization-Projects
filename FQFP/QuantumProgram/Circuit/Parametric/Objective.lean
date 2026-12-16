/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.Parametric.Optimize

/-!
# Objective-driven parametric optimization

Compare the default optimizer with unbudgeted shared phase networks and commuting
schedules. Score after recombining blocks so that depth and arbitrary whole-program
objectives account for the surrounding context.
-/

@[expose] public section

namespace QuantumProgram.Parametric

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- Attempt the shared network even when it spends more gates than the input. -/
def sharedBlock (gs : List (Instruction n)) :=
  (PhasePolynomial.sharedCandidate gs).getD gs

theorem denote_sharedBlock (gs : List (Instruction n)) : denote (sharedBlock gs) = denote gs := by
  unfold sharedBlock
  cases h : PhasePolynomial.sharedCandidate gs with
  | none => rfl
  | some => exact PhasePolynomial.sharedCandidate_sound h

/-- Move CNOTs across commuting phases, towards either end of the circuit. -/
def scheduleCnot (later : Bool) (gs : List (Instruction n)) :=
  StraightLine.prioritize Instruction.isCnot later Instruction.canPass gs

theorem denote_scheduleCnot (later : Bool) (gs : List (Instruction n)) :
    denote (scheduleCnot later gs) = denote gs :=
  StraightLine.denote_prioritize Instruction.program Instruction.isCnot later
    Instruction.commute_of_canPass gs

/-- Alternative exact schedules and resyntheses before objective-specific acceptance. -/
def candidates (rules : PairRules n) : List (StraightLine.ExactPass
    (Instruction.program (n := n))) :=
  let localPass := (optimizePass rules).weaken
    (S := fun ys xs => denote ys = denote xs) (fun h => h.denote_eq)
  let shared : StraightLine.ExactPass (Instruction.program (n := n)) :=
    ⟨StraightLine.mapRuns PhasePolynomial.inBlock sharedBlock,
      StraightLine.denote_mapRuns Instruction.program _ denote_sharedBlock⟩
  [localPass, shared, shared.andThen localPass (fun h k => h.trans k),
    ⟨scheduleCnot true, denote_scheduleCnot true⟩,
    ⟨scheduleCnot false, denote_scheduleCnot false⟩]

/-- Select an exact candidate, allowing tradeoffs in costs outside the objective. -/
def optimizeByPass (score : List (Instruction n) → β)
    (rules : PairRules n := by collect_gate_family_laws) :
    Pass (List (Instruction n)) (fun ys xs => denote ys = denote xs ∧ score ys ≤ score xs) :=
  Pass.best score (fun _ => rfl) (candidates rules)

/-- Optimize a whole-circuit score such as depth, weighted cost or a lexicographic pair. -/
def optimizeBy (score : List (Instruction n) → β) (gs : List (Instruction n))
    (rules : PairRules n := by collect_gate_family_laws) := (optimizeByPass score rules).run gs

theorem optimizeBy_spec (score : List (Instruction n) → β) (gs : List (Instruction n))
    {rules : PairRules n} :
    denote (optimizeBy score gs rules) = denote gs ∧ score (optimizeBy score gs rules) ≤ score gs :=
  (optimizeByPass score rules).sound gs

/-- Search under both the length and CNOT-count guarantees of `optimize`. -/
def optimizeBoundedPass (score : List (Instruction n) → β)
    (rules : PairRules n := by collect_gate_family_laws) :
    Pass (List (Instruction n)) (fun ys xs =>
      StraightLine.RefinesCost Instruction.program Instruction.isCnot ys xs ∧
      score ys ≤ score xs) :=
  StraightLine.bestBounded Instruction.isCnot score StraightLine.RefinesCost.refl
    (fun h l c => ⟨h, l, c⟩) (candidates rules)

end QuantumProgram.Parametric
