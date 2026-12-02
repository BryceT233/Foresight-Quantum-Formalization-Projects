/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Optimize
public import FQFP.QuantumProgram.Circuit.Parametric.Optimize

/-!
# Cancellation across commuting CNOTs

Sharing a control or target does not prevent CNOTs from commuting. This pass reuses the
parameterized backend's exact commutation law and removes only pairs of CNOT instructions.
-/

@[expose] public section

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- Commutation test allowing shared CNOT controls and targets. -/
def Instruction.cnotCanPass (g h : Instruction n) : Bool :=
  decide (g.Disjoint h) || match g, h with
    | ⟨.cnot, r⟩, ⟨.cnot, s⟩ => decide (r 0 ≠ s 1 ∧ s 0 ≠ r 1)
    | _, _ => false

/-- The extended CNOT scan is exact on the whole memory. -/
theorem Instruction.commute_of_cnotCanPass {g h : Instruction n}
    (pass : g.cnotCanPass h = true) :
    Commute g.program.toOperator h.program.toOperator := by
  rcases Bool.or_eq_true_iff.mp pass with hd | hc
  · exact (of_decide_eq_true hd : g.Disjoint h).commute
  · obtain ⟨g, r⟩ := g
    obtain ⟨gate, s⟩ := h
    cases g <;> cases gate <;> simp only [Bool.false_eq_true] at hc
    exact Parametric.commute_cnot_cnot r s (of_decide_eq_true hc).1
      (of_decide_eq_true hc).2

/-- Search for a matching CNOT through gates certified to commute with it. -/
def cancelCnot? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  match g with
  | ⟨.cnot, _⟩ =>
      StraightLine.fuseFirst? (fun h => if h = g then some [] else none) g.cnotCanPass xs
  | _ => none

/-- Cancel CNOT pairs without changing any other native gate. -/
def cancelCnots (xs : List (Instruction n)) : List (Instruction n) :=
  StraightLine.RewriteRule.optimize cancelCnot? xs

/-- Cancellation preserves the operator and never increases any selected gate count. -/
theorem cancelCnots_spec (counted : Instruction n → Bool) (xs : List (Instruction n)) :
    StraightLine.RefinesCost Instruction.program counted (cancelCnots xs) xs := by
  apply StraightLine.RewriteRule.refinesCost_optimize
  intro g tail ys hit
  obtain ⟨g, r⟩ := g
  cases g <;> simp only [cancelCnot?, reduceCtorEq] at hit
  refine StraightLine.RefinesCost.of_fuseFirst?_eq (hit := hit) ?_
    (fun _ => Instruction.commute_of_cnotCanPass)
  exact (StraightLine.PairReduction.cancel (act := Instruction.program) (counted := counted)
    (g := ⟨.cnot, r⟩) (h := ⟨.cnot, r⟩) (cnot_mul_self r)).property

end QuantumProgram.CliffordT
