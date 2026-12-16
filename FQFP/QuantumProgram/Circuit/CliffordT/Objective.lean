/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Parity
public import FQFP.QuantumProgram.Circuit.CliffordT.Tableau

/-!
# Objective-driven Clifford+T optimization

Compare exact candidates on the complete register. For instance, use `tDepth`,
`StraightLine.weightedCost price` or `fun gs => toLex (tCount gs, gs.length)`.
The bounded variant checks both default budgets on each candidate. The unrestricted variant
can trade additional Clifford gates for fewer T gates.
-/

@[expose] public section

namespace QuantumProgram.CliffordT

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- Count explicit T instructions. Primitive Toffoli gates are not decomposed. -/
def tCount (gs : List (Instruction n)) := gs.countP (Instruction.isGate .t)

/-- T layers in wire order. Non-T instructions synchronize their operands in zero time.
As with `tCount`, decompose Toffolis first to include their implementation costs. -/
def tDepth (gs : List (Instruction n)) :=
  StraightLine.durationDepth Instruction.operands (fun g => if g.isGate .t then 1 else 0) gs

/-- Move T gates later or earlier across commuting neighbors. -/
def scheduleT (later : Bool) (gs : List (Instruction n)) :=
  StraightLine.prioritize (Instruction.isGate .t) later Instruction.canPass gs

theorem denote_scheduleT (later : Bool) (gs : List (Instruction n)) :
    denote (scheduleT later gs) = denote gs :=
  StraightLine.denote_prioritize Instruction.program (Instruction.isGate .t) later
    Instruction.commute_of_canPass gs

/-- Exact alternatives for global scoring. Local optimization after phase collection
can expose an additional Clifford region, so that path also tries tableau synthesis. -/
def candidates (limits : Tableau.Limits) : List (StraightLine.ExactPass
    (Instruction.program (n := n))) :=
  let localPass := optimizePass.weaken
    (S := fun ys xs => denote ys = denote xs) (fun h => h.denote_eq)
  let tableau : StraightLine.ExactPass (Instruction.program (n := n)) :=
    ⟨fun gs => Tableau.resynthesize gs limits, fun gs => Tableau.denote_resynthesize gs limits⟩
  let parity : StraightLine.ExactPass (Instruction.program (n := n)) :=
    ⟨collectPhases, denote_collectPhases⟩
  let scheduled (later : Bool) : StraightLine.ExactPass (Instruction.program (n := n)) :=
    ⟨scheduleT later, denote_scheduleT later⟩
  let chain (p q : StraightLine.ExactPass (Instruction.program (n := n))) :
      StraightLine.ExactPass (Instruction.program (n := n)) :=
    p.andThen q (fun h k => h.trans k)
  let collected := chain parity localPass
  [localPass, tableau, parity, collected, chain localPass parity, chain collected tableau,
    scheduled true, scheduled false, chain collected (scheduled true),
    chain collected (scheduled false)]

/-- Select an exact candidate, allowing tradeoffs in costs outside the objective. -/
def optimizeByPass (score : List (Instruction n) → β) (limits : Tableau.Limits := {}) :
    Pass (List (Instruction n)) (fun ys xs => denote ys = denote xs ∧ score ys ≤ score xs) :=
  Pass.best score (fun _ => rfl) (candidates limits)

/-- Optimize the supplied objective with optional limits on tableau search. -/
def optimizeBy (score : List (Instruction n) → β) (gs : List (Instruction n))
    (limits : Tableau.Limits := {}) := (optimizeByPass score limits).run gs

theorem optimizeBy_spec (score : List (Instruction n) → β) (gs : List (Instruction n))
    (limits : Tableau.Limits := {}) :
    denote (optimizeBy score gs limits) = denote gs ∧
      score (optimizeBy score gs limits) ≤ score gs :=
  (optimizeByPass score limits).sound gs

/-- Search under both the length and T-count guarantees of `optimize`. -/
def optimizeBoundedPass (score : List (Instruction n) → β) (limits : Tableau.Limits := {}) :
    Pass (List (Instruction n)) (fun ys xs =>
      StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys xs ∧
      score ys ≤ score xs) :=
  StraightLine.bestBounded (Instruction.isGate .t) score StraightLine.RefinesCost.refl
    (fun h l c => ⟨h, l, c⟩) (candidates limits)

end QuantumProgram.CliffordT
