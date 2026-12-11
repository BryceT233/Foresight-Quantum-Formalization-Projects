/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.QuantumProgram.Examples.Shor.FirstRound
import Lean.Data.Json.Parser

/-!
Run from the FQFP checkout with
`lake env lean --run tools/shor/CheckFirstRound.lean round.json`.
-/

open QuantumProgram.Shor

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: CheckFirstRound.lean FILE.json"; return 2
  let raw ← IO.FS.readFile path
  match Lean.Json.parse raw >>= Lean.fromJson? (α := FirstRound) with
  | .error msg => IO.eprintln msg; return 2
  | .ok r =>
    unless r.validHeader do
      IO.eprintln "invalid Shor circuit header or first-cycle metadata"
      return 1
    let some ts := r.check | IO.eprintln "gate list does not certify first-round CNOT preparation"
                             return 1
    IO.println s!"PASS N={r.N} a={r.a} m={r.m} A={roundMultiplier r.N r.a (r.m - 1)} CNOT={ts.length}"
    return 0
