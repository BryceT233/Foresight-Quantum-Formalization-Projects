/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.BaselineData
public import FQFP.QuantumProgram.Examples.Shor.Optimization.Packed

/-!
# Current Shor baseline for modulus 1537 and base 2

The input is the normalized Track B macro stream in `BaselineData`.
The packed checker compares every output column, including the control and scratch.
It requires clean RCCX targets and checks every X measurement against its conditional
phase correction. QASM parsing, macro decomposition and the host loop are external.
-/

@[expose] public section

namespace QuantumProgram.Shor.Baseline

open NativeGate.Packed

/-- The cross-round Gray encoding, with the all-zero word reserved for zero. -/
def gray (x : ℕ) : ℕ :=
  if x = 0 then 0 else
    let u := x - 1
    let t := u / 512
    let p := (u % 2) ^^^ (if t = 1 then 0 else 1)
    let top := if p = 0 then t else 2 - t
    (u &&& 511) ^^^ ((u >>> 1) &&& 225) ^^^ ((u <<< 1) &&& 28) ^^^ (p <<< 8) ^^^
      (if top = 0 then 0 else 512) ^^^ (if top = 2 then 0 else 1024)

/-- Boundary zero uses plain binary. Subsequent boundaries use G(x) or G(-x). -/
def encode (j x : ℕ) : ℕ :=
  if j = 0 then x else
    gray (if j = 1 ∨ j = 2 ∨ j = 4 then x else (1537 - x) % 1537)

/-- A row of twelve ones, with the selected spacing between consecutive bits. -/
def stripes (spacing : ℕ) : ℕ :=
  (List.range 12).foldl (fun u i => u ||| (1 <<< (spacing * i))) 0

/-- Deposit bit i of a twelve-bit word into lane zero of column i. The multiplier
copies the word at offsets 3073*i and the mask selects the bit at offset 3074*i. -/
def scatter (word : ℕ) := (word * stripes 3073) &&& stripes 3074

/-- Both control values on residue one for preparation and on every residue thereafter. -/
def table (first : Bool) (boundary factor : ℕ) : ℕ :=
  let xs := if first then [1] else List.range 1537
  xs.foldl (fun v x =>
    let off := scatter (2 * encode boundary x)
    let on := scatter (2 * encode boundary (factor * x % 1537) + 1)
    (v <<< 2) ||| off ||| (on <<< 1)) 0

/-- Extract the column for a validated operand. -/
def col (u i : ℕ) : BitVec 3074 := readCol 3074 u (⟨i % 31, by lia⟩ : Fin 31)

/-- Toggle selected lanes of a validated target. -/
def toggle (u t : ℕ) (d : BitVec 3074) :=
  updateCol u (⟨t % 31, by lia⟩ : Fin 31) d

/-- Reject an erase unless the measured value equals the correcting Boolean function.
The two signs for outcome one then cancel on every lane. Outcome zero has neither sign. -/
def step (mask : BitVec 3074) (u : ℕ) (g : List ℕ) : Option ℕ := do
  match g with
  | 31 :: t :: zs =>
    guard (t < 31 && zs.all (fun z => z < 31 && z != t))
    let phase := zs.foldl (fun a z => a ^^^ col u z) 0
    guard (col u t == phase)
    return toggle u t phase
  | [32, t, a, b] =>
    guard (t < 31 && a < 31 && b < 31 && a != t && b != t && a != b)
    let phase := col u a &&& col u b
    guard (col u t == phase)
    return toggle u t phase
  | [t] =>
    guard (t < 31)
    return toggle u t mask
  | [a, t] =>
    guard (a < 31 && t < 31 && a != t)
    return toggle u t (col u a)
  | [a, b, t] =>
    guard (a < 31 && b < 31 && t < 31 && a != b && b != t && a != t)
    guard (col u t == 0)
    return toggle u t (col u a &&& col u b)
  | _ => none

/-- Compute the power schedule directly and compare complete packed output words. -/
def checks (j : ℕ) (gs : List (List ℕ)) : Bool :=
  let first := j == 0
  let mask : BitVec 3074 := if first then 3 else ~~~0
  let factor := 2 ^ (2 ^ (11 - j)) % 1537
  gs.foldlM (step mask) (table first j 1) == some (table first (j + 1) factor)

/-- Worst-case CX cost in the supplied macro expansion. -/
def cost (g : List ℕ) : ℕ :=
  match g with
  | 31 :: _ => 0
  | [32, _, _, _] => 1
  | [_, _, _] => 3
  | [_, _] => 1
  | _ => 0

theorem counts : rounds.length = 12 ∧ (rounds.flatten.map cost).sum = 3419 ∧
    rounds.flatten.countP (fun g => g.head? == some 32) = 470 ∧
    rounds.flatten.countP (fun g => g.head? == some 31) = 44 := by
  decide +kernel

theorem verified (j : Fin 12) : checks j.val rounds[j.val]! = true := by
  fin_cases j <;> decide +kernel

end QuantumProgram.Shor.Baseline
