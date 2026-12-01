/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.GateAlgebra
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Apply

/-!
# Registered gate-family laws

Mark a definition of `GateFamily.Product` with `@[gate_family_law]`. The tactic
`collect_gate_family_laws` builds a list of certified pair rules for the requested instruction
type, interpretation and gate count. Higher priorities come first. At equal priority the
registration order decides. Local and scoped registrations follow Lean's attribute scopes.
-/

public meta section

namespace QuantumProgram.StraightLine

open Lean Meta Elab Tactic

private initialize familyLaws :
    SimpleScopedEnvExtension (Name × Nat) (Array (Name × Nat)) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun entries e => (entries.filter (·.1 != e.1)).push e
    exportEntry? := fun _ e => if isPrivateName e.1 then ⟨none, none, some e⟩ else .uniform (some e)
    entryDecl? := some Prod.fst
  }

initialize registerBuiltinAttribute {
  name := `gate_family_law
  descr := "register a gate-family product for pair optimization"
  add := fun decl stx kind => MetaM.run' do
    forallTelescope (← getConstInfo decl).type fun _ body => do
      unless (← whnfUntil body ``GateFamily.Product).isSome do
        throwError "Expected a GateFamily.Product declaration, got {body}"
    familyLaws.add (decl, ← Attribute.Builtin.getPrio stx) kind
  erase := fun decl => modifyEnv fun env =>
    familyLaws.modifyState env (fun entries => entries.filter (·.1 != decl))
}

private def ruleFor? (decl : Name) (target : Expr) (goal : MVarId) : MetaM (Option Expr) :=
  withNewMCtxDepth do
    unless (← getEnv).contains decl do return none
    let law ← mkConstWithFreshMVarLevels decl
    let (args, binders, body) ← forallMetaTelescope (← inferType law)
    let some body ← whnfUntil body ``GateFamily.Product | return none
    let_expr GateFamily.Product _ key _ _ family act counted := body | return none
    unless ← isDefEq (← mkAppM ``PairRule #[act, counted]) target do return none
    synthAppInstances `collect_gate_family_laws goal args binders false true
    if ← args.anyM (fun arg => return !(← arg.mvarId!.isAssigned)) then return none
    let some dec ← synthInstance? (← mkAppM ``DecidableEq #[key]) | return none
    let rule ← mkAppOptM ``GateFamily.pairRule
      #[none, none, none, none, some act, some counted, some dec, some family,
        some (mkAppN law args)]
    return some (← instantiateMVars rule)

/-- Collect the currently visible, applicable gate-family laws into an executable list. -/
elab (name := collectGateFamilyLaws) "collect_gate_family_laws" : tactic => withMainContext do
  let goal ← getMainGoal
  let some target ← whnfUntil (← goal.getType) ``List | throwError "Expected a list of pair rules"
  let elem := target.appArg!
  unless (← whnfUntil elem ``PairRule).isSome do throwError "Expected a list of pair rules"
  let entries := (familyLaws.getState (← getEnv)).toList.mergeSort (fun a b => a.2 ≥ b.2)
  let rules ← entries.filterMapM (fun (decl, _) => ruleFor? decl elem goal)
  goal.assign (← mkListLit elem rules)
  replaceMainGoal []

end QuantumProgram.StraightLine
