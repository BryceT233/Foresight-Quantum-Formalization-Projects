/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/-
Axiomatic-AI/AxQMLib @ 1bc3602193961227cad4f5fd3ae794fb584c05b6
AxQM/Meta/Integrity.lean: check all project declarations against the standard axiom set.

Modified by Shanghai Fuxi Quantum Technology Co., Ltd. in 2026
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Authors: FQFP authors
-/
import FQFP
import Lean

/-! # Check the transitive axiom dependencies of all imported FQFP declarations -/

open Lean Elab Command

-- Use Lean's cached axiom dependencies, including those of imported opaque proofs.
run_cmd do
  let env ← getEnv
  let allowed : NameSet := .ofList [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`FQFP).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    count := count + 1
    if let .axiomInfo _ := ci then
      logError m!"{n} is a project axiom"
    let bad := (← collectAxioms n).filter (!allowed.contains ·)
    unless bad.isEmpty do
      logError m!"{n} depends on {bad.toList}"
  if count == 0 then throwError "No FQFP declarations loaded"
  logInfo m!"Checked axiom dependencies of {count} FQFP declarations"
