/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.Algebra.Word.SuzukiDefectSepticTable
meta import FQFP.Algebra.Word.SuzukiDefectSepticTable
meta import Lean.Elab.Command
meta import Lean.Elab.Tactic.Decide

/-!
# The complete degree-seven binary defect certificate

Computing the truncated table stage by stage reuses all lower-degree coefficients. Its
difference from the reduced 128-position target is an explicit multiple of
the parameter's cubic relation.

## Main results

* `defectSepticResidual_eq_nil`: the actual grouped recurrence has the target coefficients.
-/

@[expose] public section

namespace FQFP.SuzukiSepticCertificate

/-- The first `s` half-tables; only the first six prefixes are used by the certificate. -/
private def prefixTables (s : ℕ) (i : Fin s) : ParamTable := halfTables (Fin.ofNat 6 i.val)

/-- Removing the last prefix index preserves the preceding half-generators. -/
private lemma prefixTables_castSucc (s : ℕ) :
    (fun i : Fin s ↦ prefixTables (s + 1) i.castSucc) = prefixTables s := rfl

/-- At length six the prefix is the complete half-generator family. -/
private lemma prefixTables_six : prefixTables 6 = halfTables := by
  funext i
  change halfTables (Fin.ofNat 6 i.val) = halfTables i
  exact congrArg halfTables (Fin.ext (Nat.mod_eq_of_lt i.isLt))

open Lean Elab Command in
-- Materialize each truncated stage once. The evaluator supplies data, and the kernel checks
-- each entry against the recurrence and the already checked entries of the previous stage.
run_cmd do
  let mut previous : Array ParamTable := #[defectSeedTable, [], [], [], [], [], []]
  for stage in [1:7] do
    let next := (List.range 7).toArray.map fun degree =>
      advanceDefectCoeff (halfTables (Fin.ofNat 6 (stage - 1)))
        (fun n => previous[n]?.getD []) degree
    for degree in (if stage = 6 then [6] else List.range 7) do
      let table := Name.mkSimple s!"stage{stage}Degree{degree}"
      let name := mkPrivateName (← getEnv) ((← getCurrNamespace) ++ table)
      let tableName := mkIdent name
      let proofName := mkIdent (Name.mkSimple s!"stage{stage}Degree{degree}_eq")
      liftCoreM <| addDecl (.defnDecl {
        name, levelParams := [], type := toTypeExpr ParamTable
        value := toExpr (next[degree]?.getD []), hints := .abbrev, safety := .safe })
      let stageIndex := quote stage
      let degreeIndex := quote degree
      let predecessors := (List.range (degree + 1)).toArray.map fun n =>
        mkIdent (Name.mkSimple s!"stage{stage - 1}Degree{n}_eq")
      let proof ← if stage = 1 then
        `(tacticSeq| decide +kernel)
      else
        `(tacticSeq|
          rw [defectCoeffTable, prefixTables_castSucc, advanceDefectCoeff]
          simp only [List.range_succ, List.range_zero, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
            Nat.reduceSub, Nat.reduceAdd]
          rw [$[$predecessors:ident],*]
          decide +kernel)
      elabCommand (← `(command| private theorem $proofName :
        defectCoeffTable (prefixTables $stageIndex) $degreeIndex = $tableName := by $proof))
    previous := next

/-- The complete integer recurrence agrees modulo the cubic with the 128-position target. -/
theorem defectSepticResidual_eq_nil : defectSepticResidual = [] := by
  unfold defectSepticResidual
  rw [← prefixTables_six, stage6Degree6_eq]
  decide +kernel

end FQFP.SuzukiSepticCertificate
