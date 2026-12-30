/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP
import Lean
import scripts.Integrity
import audit.Alberti
import audit.Carleman
import audit.ChannelMixture
import audit.CHSH
import audit.ClassicalCoding
import audit.CliffordCSS
import audit.CopyDiscrimination
import audit.Entanglement
import audit.EntropyContinuity
import audit.EntropyEquality
import audit.ErrorCorrection
import audit.Helstrom
import audit.Measurement
import audit.MultiControl
import audit.Pauli
import audit.PauliChannel
import audit.ProcessTomography
import audit.ProductFormula
import audit.QuantumBirkhoff
import audit.QuantumInformation
import audit.QuantumInformationBounds
import audit.Query
import audit.Simulation
import audit.Stabilizer

/-!
# Evidence for the independent statement checks

Run through `tools/trotterzoo/check.py`. The audits are separate clients of FQFP.
Traverse the actual types and bodies, including private and generated declarations.
Keep Mathlib out of the graph but follow all dependencies in the axiom check.
-/

open Lean Elab Command

private def projectModule? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  guard ((`FQFP).isPrefixOf m || (`audit).isPrefixOf m)
  return m

private def declarationKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

-- A bridge may quantify shared parameters outside the iff. Restore those
-- binders before comparing each side, so that assumptions cannot disappear.
private def checkType (target : String) (params : List Name) (type : Expr) : MetaM Unit := do
  let info ← getConstInfo target.toName
  unless info.levelParams.length == params.length do
    throwError "Different universe counts for {target}"
  let expected := info.instantiateTypeLevelParams (params.map Level.param)
  unless ← Meta.withTransparency .all (Meta.isDefEq type expected) do
    throwError "No definitional match for {target}. Review the proof of coverage."

private def checkComparison (row : String) : MetaM Unit := do
  match row.splitOn " " with
  | ["exact", witness, library] =>
    let p ← getConstInfo witness.toName
    checkType library p.levelParams p.type
  | ["iff", bridge, witness, library] =>
    let b ← getConstInfo bridge.toName
    Meta.forallTelescope b.type fun xs body => do
      let_expr Iff q p := body | throwError "Expected an equivalence at {bridge}"
      checkType library b.levelParams (← Meta.mkForallFVars xs q)
      checkType witness b.levelParams (← Meta.mkForallFVars xs p)
  | ["reverse", witness, library] =>
    -- A reverse-only witness takes the unproved paper claim as its last premise.
    let b ← getConstInfo witness.toName
    Meta.forallTelescope b.type fun xs q => do
      let some h := xs.back? | throwError "Expected a premise at {witness}"
      unless ← Meta.isProp (← Meta.inferType h) do throwError "Expected a proposition at {witness}"
      checkType library b.levelParams (← Meta.mkForallFVars xs.pop q)
  | ["constant", witness] =>
    let b ← getConstInfo witness.toName
    Meta.forallTelescope b.type fun _ body => do
      unless (← Meta.zetaReduce body).isAppOf ``LT.lt do
        throwError "Expected a strict comparison at {witness}"
  | [status, witness, statement] =>
    unless status == "refuted" || status == "corrected" do
      throwError "Invalid comparison {row}"
    -- Require the entire closed proposition. A false special case is useful evidence
    -- only after deriving the negation of the original universal statement from it.
    let s ← getConstInfo statement.toName
    unless s.type.isProp && s.levelParams.isEmpty do
      throwError "Expected a closed proposition at {statement}"
    let p := mkConst s.name
    checkType witness [] (if status == "refuted" then mkNot p else p)
  | _ => throwError "Invalid comparison {row}"

-- A lambda repeats its argument type inside the value. Traverse only term positions
-- after eliminating local definitions, including unused `have` proofs. Keep the
-- original constants separately for the complete declaration graph.
private def proofConstants (value : Expr) : MetaM (Array Name) := do
  let rec visit (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
    if (← get).1.contains e then return
    modify fun (seen, names) => (seen.insert e, names)
    match e with
    | .const n _ => modify fun (seen, names) => (seen, names.insert n)
    | .app f a => visit f; visit a
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => visit b
    | _ => pure ()
  -- Large generated coefficient tables can exceed the recursion limit in zetaReduce.
  -- A closed term without lets or lambdas is already in beta-zeta normal form.
  let body ← if (value.find? fun e => e.isLet || e.isLambda).isSome then
    Core.betaReduce (← Meta.zetaReduce value)
  else
    pure value
  let (_, (_, names)) := (visit body).run ({}, {})
  return names.toList.toArray

private theorem typeOnly (_h : Qudit.Qubit.T_mul_self = Qudit.Qubit.T_mul_self) : True :=
  True.intro

private theorem unusedProof : True := by
  have _h := Qudit.Qubit.T_mul_self
  exact True.intro

private theorem ignoredArgument : True :=
  (fun _ => True.intro) Qudit.Qubit.T_mul_self

run_cmd do
  let cited := ``Qudit.Qubit.T_mul_self
  for n in [``typeOnly, ``unusedProof, ``ignoredArgument] do
    let some v := (← getConstInfo n).value? (allowOpaque := true) | throwError "Missing body {n}"
    if (← liftTermElabM (proofConstants v)).contains cited then
      throwError "Spurious proof dependency in {n}"
  unless (← liftTermElabM (proofConstants (mkConst cited))).contains cited do
    throwError "Lost a direct proof dependency"
  -- Exercise the same deeply nested application shape as generated table data.
  let mut nested := mkConst ``Nat.zero
  for _ in [:2048] do
    nested := mkApp (mkConst ``Nat.succ) nested
  unless (← liftTermElabM (proofConstants nested)).contains ``Nat.zero do
    throwError "Lost a dependency in a deeply nested expression"

run_cmd do
  let env ← getEnv
  let some dir ← IO.getEnv "FQFP_AUDIT_DIR" | throwError "Run tools/trotterzoo/check.py"
  let dir := System.FilePath.mk dir
  let roots := (← IO.FS.lines (dir / "roots.txt")).map String.toName
  let physical := (← IO.FS.lines (dir / "physical.txt")).map String.toName
  FQFPIntegrity.checkSignatures physical.toList
  for row in ← IO.FS.lines (dir / "comparisons.txt") do
    liftTermElabM (checkComparison row)
  let mut axiomRoots := roots
  let mut checked : NameSet := {}
  let mut theorems := #[]
  for (n, ci) in env.constants do
    let some m := projectModule? env n | continue
    unless (`audit).isPrefixOf m do continue
    if let .axiomInfo _ := ci then throwError "Unexpected audit axiom {n}"
    axiomRoots := axiomRoots.push n
    -- Keep generated equations such as `sampledChannel.eq_1` out of the list of targets.
    if ci.isTheorem && n.getPrefix == `FQFP.Audit && !n.isInternal then
      checked := checked.insert m
      theorems := theorems.push (m.toString, n.toString)
  let deps ← FQFPIntegrity.checkedAxioms axiomRoots
  for path in ← System.FilePath.walkDir "audit" do
    if path.extension == some "lean" then
      unless checked.contains (← moduleNameOfFileName path none) do
        throwError "No named audit theorems loaded from {path}"
  -- The release checker also includes results outside the website catalog.
  IO.FS.writeFile (dir / "theorems.json") (toJson theorems).compress
  let out ← IO.FS.Handle.mk (dir / "graph.jsonl") .write
  let isRoot := NameSet.ofList roots.toList
  let mut pending := roots.toList
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some m := projectModule? env n | throwError "Unknown project declaration {n}"
    let ci ← getConstInfo n
    let localNames := fun (deps : Array Name) =>
      (deps.filter fun d => d != n && (projectModule? env d).isSome).qsort Name.lt
    let types := localNames ci.type.getUsedConstants
    -- In particular, value? without allowOpaque misses the bodies of theorems.
    let (values, proofs) ← match ci.value? (allowOpaque := true) with
      | some v => do
        let values := localNames v.getUsedConstants
        let proofs ← liftTermElabM (proofConstants v)
        pure (values, localNames proofs)
      | none => pure (#[], #[])
    pending := types.toList ++ values.toList ++ pending
    let mut fields := [("name", toJson n.toString), ("module", toJson m.toString),
      ("kind", toJson (declarationKind ci)), ("typeDeps", toJson (types.map toString)),
      ("valueDeps", toJson (values.map toString)), ("proofDeps", toJson (proofs.map toString))]
    if isRoot.contains n then
      let some axioms := deps.find? n | throwError "Missing axiom audit for {n}"
      let some loc ← findDeclarationRanges? n | throwError "Missing source location for {n}"
      let signature ← liftTermElabM do
        return (← PrettyPrinter.ppSignature n).fmt.pretty
      fields := [("line", toJson loc.selectionRange.pos.line),
        ("signature", toJson signature), ("axioms", toJson (axioms.map toString))] ++ fields
    out.putStrLn (Json.mkObj fields).compress
  out.flush
  logInfo m!"Checked audit axioms and traced {seen.size} declarations from {roots.size} roots"
