/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.Optimization.Routing

/-!
# Direct controlled shifts through two work bits

Replace a transfer through two temporary wires by shifting the high bit first.
The control wires may be different copies of the enable. The symbolic prefix check
validates their values, the availability of the destination and the effects of any
interleaved instructions. No assumption about a fixed gate order is needed for soundness.
-/

@[expose] public section

namespace QuantumProgram.Shor.NativeGate

variable {n : ℕ}

/-- Work wires and temporary storage in a staged two-bit left shift. -/
structure ShiftPair (n : ℕ) where
  /-- Low source. -/
  low : Fin n
  /-- High source, also the destination of the low bit. -/
  high : Fin n
  /-- Destination of the high bit. -/
  dest : Fin n
  /-- Temporary wire holding the low bit. -/
  lowTemp : Fin n
  /-- Temporary wire holding the high bit. -/
  highTemp : Fin n

/-- Propose skipping both stores and changing the two loads to direct moves.
This proposal alone has no correctness guarantee. Use `ShiftPair.pass` to validate it. -/
def ShiftPair.candidate (s : ShiftPair n) (gs : List (NativeGate n)) : List (NativeGate n) :=
  gs.filterMap fun g => match g with
    | .cswap c i j _ _ _ =>
      if (i = s.low ∧ j = s.lowTemp) ∨ (i = s.high ∧ j = s.highTemp) then none
      else if i = s.lowTemp ∧ j = s.high then
        if h : c ≠ s.high ∧ c ≠ s.dest ∧ s.high ≠ s.dest then
          some (.cswap c s.high s.dest h.1 h.2.1 h.2.2)
        else some g
      else if i = s.highTemp ∧ j = s.dest then
        if h : c ≠ s.low ∧ c ≠ s.high ∧ s.low ≠ s.high then
          some (.cswap c s.low s.high h.1 h.2.1 h.2.2)
        else some g
      else some g
    | _ => some g

/-- Check the complete prefix before committing to the direct shift. -/
def ShiftPair.pass (s : ShiftPair n) (width stop : ℕ) :
    Pass (List (NativeGate n)) (AgreesOnClean width) :=
  routePrefix width stop s.candidate

end QuantumProgram.Shor.NativeGate
