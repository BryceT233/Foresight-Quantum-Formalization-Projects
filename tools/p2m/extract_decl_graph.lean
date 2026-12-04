/-
Stage 1 of the full-project upload extracts a declaration graph from the elaborated
environment in one pass. See references/upload_full_project.md (Phase 1) and the
worked run in examples/upload_full_project/.

Each JSON line records a declaration's name, module, kind, privacy, source span and
dependencies within the project. Statement dependencies (typeDeps) determine which
definitions need to be importable. Proof dependencies (valueDeps) determine the
reduction edges and inline helpers.

Copy this file into the built source project and edit the two EDIT lines. From the
project root, run
  lake env lean extract_decl_graph.lean
The command writes scratch/p2m/decl_graph.jsonl. Use the Stage 2
extractor, scripts/extract_sketch_info.lean, for proof boundaries and positions
of references inside declarations.
-/
-- EDIT: import every root module of the project (transitively covers the rest)
import FQFP
open Lean

run_meta do
  let env ← getEnv
  -- EDIT: the project's top-level namespace/module prefix
  let projPrefix := `FQFP
  let isProj : Name → Bool := fun m => projPrefix.isPrefixOf m
  let modNames := env.header.moduleNames
  let getMod : Name → Option Name := fun n =>
    match env.getModuleIdxFor? n with
    | some idx => modNames[idx.toNat]?
    | none => none
  -- PITFALL: private decls are `_private.…` and isInternal-true; dropping them makes
  -- their spans and dependencies invisible. Keep them via privateToUserName?.
  let keep : Name → Bool := fun n => !n.isInternal || (privateToUserName? n).isSome
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless keep n do continue
    let mod? := getMod n
    if mod?.isNone then continue
    let m := mod?.getD Name.anonymous
    unless isProj m do continue
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
      | .quotInfo _ => "quot"
    -- On Lean ≥ 4.30, match theorem info directly since `ci.value?` returns none.
    let usedT := ci.type.getUsedConstants
    let usedV := match ci with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants
      | _ => #[]
    -- Traverse filtered auxiliaries such as `foo.proof_1` to collect dependencies
    -- from proof fields in structure literals. Auxiliaries such as `foo.match_1`,
    -- `foo.eq_*` and class internals may be exported with startLine 0. Consumers
    -- drop these spanless rows after computing reachability because the compiler
    -- regenerates them with their parent declaration.
    let collect (seed : Array Name) : Std.HashSet Name := Id.run do
      let mut acc : Std.HashSet Name := {}
      let mut visited : Std.HashSet Name := {}
      let mut work := seed.toList
      while h : work ≠ [] do
        let u := work.head h
        work := work.tail
        if u == n || visited.contains u then continue
        visited := visited.insert u
        let um? := getMod u
        if um?.isNone then continue
        let um := um?.getD Name.anonymous
        unless isProj um do continue
        if keep u then
          acc := acc.insert u
        else
          match env.find? u with
          | some ci' =>
            let more := ci'.type.getUsedConstants ++ (match ci' with
              | .thmInfo t => t.value.getUsedConstants
              | .defnInfo dd => dd.value.getUsedConstants
              | _ => #[])
            work := more.toList ++ work
          | none => pure ()
      return acc
    let tdeps := collect usedT
    let vdeps := collect usedV
    let range ← findDeclarationRanges? n
    let (sl, el) := match range with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let tstr := String.intercalate "," (tdeps.toList.map (s!"\"{·}\""))
    let vstr := String.intercalate "," (vdeps.toList.map (s!"\"{·}\""))
    let isPriv := (privateToUserName? n).isSome
    let userName := (privateToUserName? n).getD n
    -- Instances vanish from elaborated proof terms, so reachability alone
    -- would drop them; consumers use this flag to add every instance in the
    -- vendored tree as an extra reachability root (overriding dead-code
    -- elimination). Never detect instances by searching source text.
    let isInst ← Lean.Meta.isInstance n
    lines := lines.push s!"\{\"name\":\"{n}\",\"module\":\"{m}\",\"kind\":\"{kind}\",\"isPrivate\":{isPriv},\"isInstance\":{isInst},\"userName\":\"{userName}\",\"startLine\":{sl},\"endLine\":{el},\"typeDeps\":[{tstr}],\"valueDeps\":[{vstr}]}"
  IO.FS.createDirAll "scratch/p2m"
  IO.FS.writeFile "scratch/p2m/decl_graph.jsonl" (String.intercalate "\n" lines.toList)
  logInfo s!"wrote {lines.size} declarations"
