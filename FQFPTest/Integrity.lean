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

/-! # Check public module coverage and transitive axiom dependencies -/

open Lean Elab Command

-- This file imports private declarations for the axiom audit. Follow the original
-- public import edges separately, so a private dependency cannot mask an omitted export.
run_cmd do
  let env ← getEnv
  let mut pending := [`FQFP]
  let mut uncheckedDirect : NameSet := {}
  let mut exported : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if exported.contains name then continue
    exported := exported.insert name
    let some idx := env.getModuleIdx? name | throwError "Module {name} is missing"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      if dep.isExported && (`FQFP).isPrefixOf dep.module then
        if name == `FQFP then
          uncheckedDirect := uncheckedDirect.insert dep.module
        else if uncheckedDirect.contains dep.module then
          logError m!"Remove {dep.module} from FQFP.lean, already exported by {name}"
          uncheckedDirect := uncheckedDirect.erase dep.module
        pending := dep.module :: pending
  let mut count : Nat := 0
  for path in ← System.FilePath.walkDir "FQFP" do
    unless path.extension == some "lean" do continue
    let name ← moduleNameOfFileName path none
    unless exported.contains name do
      logError m!"{path} is not publicly imported by FQFP"
    count := count + 1
  if count == 0 then throwError "No FQFP sources found"
  logInfo m!"Checked public imports of {count} FQFP modules"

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
