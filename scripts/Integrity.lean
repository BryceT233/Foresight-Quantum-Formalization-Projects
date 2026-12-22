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
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! # Check public coverage, dependency boundaries and transitive axiom dependencies -/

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

-- Keep a witness path for diagnostics. Breadth-first search reports a shortest path and
-- expands each import once, even when many mathematical modules share prerequisites.
private def forbiddenPath (roots : List Name) (deps : Name → Array Name)
    (forbidden : Name → Bool) : Option (List Name) := Id.run do
  let mut pending : Std.Queue (Name × List Name) := .empty
  for n in roots do pending := pending.enqueue (n, [])
  let mut seen : NameSet := {}
  while let some ((n, path), rest) := pending.dequeue? do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden n then return some (n :: path).reverse
    for dep in deps n do
      pending := pending.enqueue (dep, n :: path)
  return none

private def renderPath (path : List Name) : String :=
  String.intercalate " → " (path.map toString)

private def quantumModule (n : Name) : Bool :=
  (`FQFP.CQM).isPrefixOf n || (`FQFP.QuantumProgram).isPrefixOf n

-- Carleman is an application. Every other non-quantum subtree is a mathematical foundation.
-- Unlike public coverage, dependency direction concerns all edges, even through a helper module
-- outside FQFP. In particular, never filter on Import.isExported here.
private def foundationViolation (modules : Array Name) (imports : Name → Array Import) :=
  let roots := modules.toList.filter fun n =>
    n != `FQFP && (`FQFP).isPrefixOf n && !quantumModule n && !(`FQFP.Carleman).isPrefixOf n
  forbiddenPath roots (fun n => (imports n).map (·.module)) quantumModule

#guard foundationViolation #[`FQFP.Algebra.Test] (fun n =>
    if n == `FQFP.Algebra.Test then #[{ module := `Helper, isExported := false }]
    else if n == `Helper then #[{ module := `FQFP.CQM.Test }]
    else #[]) == some [`FQFP.Algebra.Test, `Helper, `FQFP.CQM.Test]
#guard foundationViolation #[`FQFP.Analysis.Test] (fun _ =>
    #[{ module := `FQFP.QuantumProgram.Test }]) ==
  some [`FQFP.Analysis.Test, `FQFP.QuantumProgram.Test]

run_cmd do
  let env ← getEnv
  let imports (n : Name) := match env.getModuleIdx? n with
    | some idx => env.header.moduleData[idx.toNat]!.imports
    | none => #[]
  if let some path := foundationViolation env.header.moduleNames imports then
    throwError "Mathematical foundation depends on quantum code: {renderPath path}"
  logInfo "Checked mathematical foundation imports"

namespace FQFPIntegrity

-- Protect additional interfaces even if they are absent from the statement index.
-- The audit driver checks every physical entry in the index with the same traversal.
private def highLevelAPI : List Name := [
  ``Qudit.Density.isGLB_fidelity_sq,
  ``Qudit.Density.LOCCConvertible,
  ``Qudit.Density.LOCCWithin,
  ``Qudit.Density.ConvertsBlocks,
  ``Qudit.Density.IsDistillationRate,
  ``Qudit.Density.IsDilutionRate,
  ``Qudit.Density.distillableEntanglement,
  ``Qudit.Density.entanglementCost,
  ``Qudit.Density.Majorize,
  ``Qudit.Density.loccConvertible_pure_iff_majorize,
  ``Qudit.Density.loccConvertible_pure_iff_spectralExcess_le,
  ``Qudit.UnitState.schmidtWeightSum,
  ``Qudit.UnitState.loccConvertible_iff_schmidtWeightSum_le,
  ``Qudit.UnitState.loccConvertible_iff_forall_lt_schmidtRank,
  ``Qudit.Catalysis.not_loccConvertible,
  ``Qudit.Catalysis.loccConvertible_bipartiteTensor,
  ``Qudit.Density.isSeparable_iff_exists_LOCC_preparation,
  ``Qudit.Density.relativeEntropyEntanglement_eq_zero_iff,
  ``Qudit.LOCCProtocol.Transforms,
  ``Qudit.LOCCProtocol.Transcript,
  ``Qudit.LOCCProtocol.toInstrument,
  ``Qudit.LOCCProtocol.toChannel_toInstrument,
  ``Qudit.LOCCProtocol.ensures_iff_forall_transcript,
  ``Qudit.LOCCProtocol.transforms_iff_forall_transcript,
  ``Qudit.LOCCProtocol.transforms_pure_iff_map_eq,
  ``Qudit.LOCCProtocol.toInstrument_seq,
  ``Qudit.LOCCProtocol.Transforms.map_eq,
  ``Qudit.LOCCProtocol.ensures_isSeparable,
  ``Qudit.LOCCProtocol.Transforms.isSeparable,
  ``Qudit.LOCCProtocol.Transforms.relativeEntropyEntanglement_le,
  ``Qudit.LOCCProtocol.Transforms.entanglementRobustness_le,
  ``QuantumProgram.teleportationLOCC_transforms,
  ``QuantumProgram.teleportationLOCC_tensor_map,
  ``QuantumProgram.teleportationLOCCInstrument_eq,
  ``Qudit.POVM.extend,
  ``Qudit.POVM.probability_extend_map_some,
  ``Qudit.POVM.probability_extend_map_none,
  ``NormalState.POVM.probability_extend_subtype_none,
  ``NormalState.POVM.probability_extend_subtype_some_div_retained,
  ``NormalState.POVM.probability_extend_subtype_some_of_retained_eq_zero,
  ``Qudit.POVM.outcomeDistribution,
  ``Qudit.Ensemble.measuredMutualInfo,
  ``Qudit.Ensemble.measuredMutualInfo_le_holevoChi,
  ``Qudit.ProductStateCode.error,
  ``Qudit.ProductStateCode.averageError,
  ``Qudit.ProductStateCode.maxError,
  ``Qudit.ProductStateCode.one_sub_averageError_mul_log_card_le,
  ``Qudit.QuantumChannel.AchievesProductStateRate,
  ``Qudit.QuantumChannel.productStateCapacity,
  ``Qudit.QuantumChannel.productStateCapacity_le_holevoChi,
  ``Qudit.QuantumChannel.exists_productStateCode_averageError_le,
  ``Qudit.QuantumChannel.achievesProductStateRate_of_lt_holevoChi,
  ``Qudit.QuantumChannel.holevoChi_le_productStateCapacity,
  ``Qudit.QuantumChannel.productStateCapacity_eq_holevoChi,
  ``Qudit.QuantumChannel.Corrects,
  ``Qudit.QuantumChannel.Corrects.subcode,
  ``Qudit.QuantumChannel.Corrects.seq,
  ``Qudit.QuantumChannel.RecoversSubsystem,
  ``QuantumProgram.ProjectiveRecovery.forget_record,
  ``QuantumProgram.BitFlipCode.corrects_flip,
  ``QuantumProgram.PauliString.observable,
  ``QuantumProgram.PauliString.readout,
  ``QuantumProgram.PauliString.density_ext,
  ``QuantumProgram.PauliString.channel_ext,
  ``QuantumProgram.PauliString.TomographyComplete.density_ext_readout,
  ``QuantumProgram.PauliString.TomographyComplete.channel_ext_readout,
  ``QuantumProgram.RealizesBorrowedSubroutine,
  ``QuantumProgram.CliffordT.ImplementsBitStep.toChannel_eq,
  ``QuantumProgram.CliffordT.borrowedMultiControlledX_reindex,
  ``QuantumProgram.CliffordT.borrowedThreeControlledX_correct,
  ``QuantumProgram.RealizesBorrowedSubroutine.toChannel_eq]

private def rawRepresentation (n : Name) : Bool :=
  [``Matrix, ``CStarMatrix, ``Vector, ``EuclideanSpace, ``PiLp,
   ``LinearMap, ``ContinuousLinearMap, ``Module.End,
   ``Module.Basis, ``OrthonormalBasis, ``HilbertBasis, ``LinearPMap,
   ``Qudit.state, ``Qudit.Operator, ``Qudit.ZBasis,
   ``Qudit.ithKet, ``QuantumProgram.registerBasis, ``QuantumProgram.qubitWordBasis].any
    (·.isPrefixOf n)

-- Recognize the expanded forms of finite complex matrices and Lp vectors.
-- A single finite index can also label physical outcomes, so leave ordinary
-- indexed families and unrelated uses of WithLp alone.
private def signatureConstants (e : Expr) : Array Name := Id.run do
  let complexRow := fun (t : Expr) =>
    t.isForall && t.bindingDomain!.isAppOf ``Fin && t.bindingBody!.isConstOf ``Complex
  let deps := e.getUsedConstants
  unless deps.contains ``Fin && deps.contains ``Complex do return deps
  if (e.find? fun t => t.isForall && t.bindingDomain!.isAppOf ``Fin &&
      complexRow t.bindingBody!).isSome then
    return deps.push ``Matrix
  if (e.find? fun t => t.isAppOfArity ``WithLp 2 && complexRow t.appArg!).isSome then
    return deps.push ``PiLp
  return deps

-- Follow elaborated signatures, including implicit arguments and polymorphic type aliases.
-- Independent audits may state a proposition using a local definition. Inspect its content
-- too, so checking an erratum cannot stop at the type Prop. Library operations and predicates
-- are abstractions. Keep their implementations, and all theorem proofs, out of the traversal.
private def signatureDependencies (env : Environment) (n : Name) : Array Name := Id.run do
  let mut audit := true
  if let some idx := env.getModuleIdxFor? n then
    let m := env.header.moduleNames[idx.toNat]!
    audit := (`audit).isPrefixOf m
    unless audit || (`FQFP).isPrefixOf m do return #[]
  let some ci := env.find? n | return #[]
  let deps := signatureConstants ci.type
  if let .defnInfo d := ci then
    let codomain := d.type.getForallBody
    let isAlias := codomain.isSort && !codomain.isProp
    if (audit || isAlias) && n != ``Qudit.UnitState && n != ``Qudit.Observable then
      return deps ++ signatureConstants d.value
  return deps

private def representationPath (env : Environment) (n : Name) : Option (List Name) :=
  forbiddenPath [n] (signatureDependencies env) rawRepresentation

/-- Check physical declarations, including statements imported from audit modules. -/
def checkSignatures (names : List Name) : CommandElabM Unit := do
  let env ← getEnv
  for n in names do
    unless env.contains n do throwError "Missing high-level declaration {n}"
    if let some path := representationPath env n then
      logError m!"Raw representation in a high-level signature: {renderPath path}"
  logInfo m!"Checked {names.length} high-level physics signatures"

-- Negative controls are private to this script. The same matrix is fine in a proof.
private abbrev HiddenMatrix := Matrix Unit Unit Nat

private theorem exposesMatrix (x : HiddenMatrix) : x = x := rfl

private def hiddenStatement : Prop := ∀ x : HiddenMatrix, x = x

private abbrev HiddenCStarMatrix := CStarMatrix (Fin 2) (Fin 2) ℂ

private theorem exposesCStarMatrix (x : HiddenCStarMatrix) : x = x := rfl

private theorem exposesCoordinates {n : ℕ} (x : Fin n → Fin n → ℂ) : x = x := rfl

private theorem exposesVector {n : ℕ} (x : WithLp 2 (Fin n → ℂ)) : x = x := rfl

private theorem indexedFamily (x : Fin 2 → ℂ) : x = x := rfl

private theorem proofUsesMatrix : True :=
  (fun _ : HiddenMatrix => True.intro) 0

run_cmd do
  let env ← getEnv
  let check := representationPath env
  unless check ``exposesMatrix == some [``exposesMatrix, ``HiddenMatrix, ``Matrix] do
    throwError "Expected to detect a matrix behind a type alias"
  unless check ``hiddenStatement == some [``hiddenStatement, ``HiddenMatrix, ``Matrix] do
    throwError "Expected to inspect a named audit proposition"
  for n in [``exposesCStarMatrix, ``exposesCoordinates, ``exposesVector,
      ``Qudit.Density.op, ``Qudit.ket, ``QuantumProgram.PauliString.readoutBasis,
      ``HarmonicOscillator.numberBasis, ``EnergyBasis.operator] do
    if (check n).isNone then throwError "Expected to detect raw representation in {n}"
  if (check ``proofUsesMatrix).isSome then throwError "Inspected a theorem proof"
  if (check ``indexedFamily).isSome then throwError "Rejected an indexed scalar family"
  checkSignatures highLevelAPI

end FQFPIntegrity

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
