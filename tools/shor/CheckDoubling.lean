/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Examples.Shor.DoublingCertificate
import Lean.Data.Json.Parser

/-! Run with `lake env lean --run tools/shor/CheckDoubling.lean cycle.json`. -/

open QuantumProgram.Shor

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: CheckDoubling.lean FILE.json"; return 2
  let raw ← IO.FS.readFile path
  match Lean.Json.parse raw >>= Lean.fromJson? (α := CycleSlice) with
  | .error msg => IO.eprintln msg; return 2
  | .ok r =>
    unless r.isDoublingCycle do
      IO.eprintln "invalid layout or cycle is not a scheduled noninitial doubling"
      return 1
    match r.checkDoubling with
    | none => IO.eprintln "invalid gate or incorrect physical output"; return 1
    | some gs =>
      IO.println s!"PASS N={r.N} cycle={r.cycle.roundIndex} gates={gs.length} inputs={2 * r.N}"
      return 0
