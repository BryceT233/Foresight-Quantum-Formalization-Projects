/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public meta import Lean
import all Lean.Util.CollectAxioms

/-! # Batched axiom collection for the library and statement audits -/

open Lean Elab Command

namespace FQFPIntegrity

/-- Run the same collector as Lean's `collectAxiomsCore` with a shared dependency cache.
The caller must load private proof bodies. Reject incomplete results for every root. -/
public meta def checkedAxioms (names : Array Name) : CommandElabM (NameMap (Array Name)) := do
  let env ← getEnv
  let allowed : NameSet := .ofList [``propext, ``Classical.choice, ``Quot.sound]
  let results := CollectAxioms.runM (env.setExporting false)
    (names.mapM CollectAxioms.collectAndGet)
  let mut deps : NameMap (Array Name) := {}
  for n in names, result in results do
    unless env.contains n do throwError "Unknown declaration {n}"
    unless result.unresolved.isEmpty do
      throwError "Unresolved axiom dependencies of {n}: {result.unresolved}"
    let bad := result.axioms.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "Unexpected axioms for {n}: {bad.toList}"
    deps := deps.insert n result.axioms
  return deps

end FQFPIntegrity
