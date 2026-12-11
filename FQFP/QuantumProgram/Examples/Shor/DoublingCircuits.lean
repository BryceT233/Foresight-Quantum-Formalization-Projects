/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.StraightLine.Depth
public import FQFP.QuantumProgram.Examples.Shor.DoublingCertificate
public import FQFP.QuantumProgram.Examples.Shor.ParallelEvaluation

/-!
# Sharing the carry network in controlled doubling modulo 1159

The twelve-bit shifted word fits both the idle residue and twice the active residue.
Adding the constant `2^12 - 1159` overflows precisely when the shifted word needs reduction.
The reference comparator uncomputes its intermediate carries before a separate conditional
adder recomputes them. The optimized circuit retains them until their sum bits are written.
Both definitions below generate physical gates directly.
-/

@[expose] public section

namespace QuantumProgram.Shor

namespace DoublingCircuits

/-- Both implementations reserve the same 26 physical wires. -/
abbrev Gate := NativeGate 26

/-- Wire indices of the shared layout. -/
abbrev Wire := Fin 26

/-- The external enable. -/
def control : Wire := 0

/-- Reduction flag, also the carry out of column eleven. -/
def flag : Wire := 24

/-- Clean scratch for a two-control toggle. -/
def scratch : Wire := 25

/-- Little-endian data wires including the high shift bit. -/
def data (i : Fin 12) : Wire := ⟨1 + i.val, by lia⟩

/-- Carry out of each column, with the last carry on the flag wire. -/
def carry (i : Fin 12) : Wire := ⟨13 + i.val, by lia⟩

/-- Unsigned twelve-bit representation of minus the modulus. -/
def addend := 2 ^ 12 - 1159

/-- Two-control toggle for distinct data wires with initially clean scratch. -/
def toggleAnd (a b t : Wire) (hab : a ≠ b) (has : a ≠ scratch)
    (hbs : b ≠ scratch) (hts : t ≠ scratch) : List Gate :=
  let swap := NativeGate.cswap a b scratch hab has hbs
  [swap, .cnot scratch t hts.symm, swap]

theorem data_ne_scratch (i : Fin 12) : data i ≠ scratch := by
  simp only [data, scratch, ne_eq, Fin.ext_iff]; simp; lia

theorem carry_ne_scratch (i : Fin 12) : carry i ≠ scratch := by
  simp only [carry, scratch, ne_eq, Fin.ext_iff]; simp; lia

theorem data_ne_carry (i j : Fin 12) : data i ≠ carry j := by
  simp only [data, carry, ne_eq, Fin.ext_iff]; lia

/-- Controlled left shift into the initially clean high bit. -/
def shift : List Gate :=
  (List.finRange 11).reverse.map fun i =>
    .cswap control (data i.castSucc) (data i.succ)
      (by simp [control, data, Fin.ext_iff]; lia)
      (by simp [control, data, Fin.ext_iff])
      (by simp [data, Fin.ext_iff])

/-- Toggle the next carry. A zero constant bit propagates an AND, a one bit an OR. -/
def carryStep : Fin 12 → List Gate := Fin.cases
  [.cnot (data 0) (carry 0) (data_ne_carry _ _)] fun j =>
    let d := data j.succ
    let p := carry j.castSucc
    let t := carry j.succ
    let both := toggleAnd d p t (data_ne_carry _ _) (data_ne_scratch _)
      (carry_ne_scratch _) (carry_ne_scratch _)
    if addend.testBit j.succ.val then
      [.cnot d t (data_ne_carry _ _), .cnot p t (by simp [p, t, carry, Fin.ext_iff])] ++ both
    else both

/-- Generate carry outs of columns zero through ten in order. -/
def lowerCarries : List Gate :=
  (List.finRange 11).flatMap fun i => carryStep i.castSucc

/-- Standalone overflow test that returns its lower carry wires to zero. -/
def compare : List Gate := lowerCarries ++ carryStep 11 ++ lowerCarries.reverse

/-- Write high sum bits first, erasing each carry before modifying its inputs. -/
def finish : List Gate :=
  let high := (List.finRange 11).reverse.flatMap fun j =>
    let d := data j.succ
    let p := carry j.castSucc
    let fromCarry := toggleAnd flag p d (by simp [flag, p, carry, Fin.ext_iff]; lia)
      (by decide) (carry_ne_scratch _) (data_ne_scratch _)
    let fromConstant := if addend.testBit j.succ.val then
      [NativeGate.cnot flag d (by simp [flag, d, data, Fin.ext_iff]; lia)] else []
    fromCarry ++ fromConstant ++ (carryStep j.castSucc).reverse
  high ++ [.cnot flag (data 0) (by decide)] ++
    toggleAnd control (data 0) flag (by decide) (by decide) (by decide) (by decide)

/-- Compare with 1159, erase the comparator scratch, then add under the reduction flag. -/
def reference : List Gate := shift ++ compare ++ lowerCarries ++ finish

/-- Share the lower eleven carries between the comparator and the conditional adder. -/
def optimized : List Gate := shift ++ lowerCarries ++ carryStep 11 ++ finish

/-- Carry reuse preserves every physical basis word, including all scratch wires. -/
theorem run_optimized (w : BitVec 26) :
    NativeGate.run optimized w = NativeGate.run reference w := by
  simp only [reference, optimized, compare, NativeGate.run_append, NativeGate.run_after_reverse]

/-- Reusing the carries preserves the exact unitary on the entire physical register. -/
theorem unitary_optimized : NativeGate.unitary optimized = NativeGate.unitary reference := by
  have hp : NativeGate.permutation optimized = NativeGate.permutation reference := by
    apply Equiv.ext
    intro w
    simp only [NativeGate.permutation_apply, run_optimized]
  unfold NativeGate.unitary
  rw [hp]

/-- Number of CSWAPs and CNOTs in each circuit, in that order. -/
theorem gate_counts :
    (reference.countP (fun g => g matches .cswap ..),
      reference.countP (fun g => g matches .cnot ..), reference.length) = (117, 115, 232) ∧
    (optimized.countP (fun g => g matches .cswap ..),
      optimized.countP (fun g => g matches .cnot ..), optimized.length) = (77, 69, 146) := by
  decide +kernel

/-- Single-block depth, with idle input wires and unit-duration native CSWAP and CNOT. -/
theorem depths :
    StraightLine.depth NativeGate.chargedOperands reference = 181 ∧
    StraightLine.depth NativeGate.chargedOperands optimized = 119 := by decide +kernel

private def batchResidue (block : Fin 19) (i : Fin 64) : ℕ :=
  min (64 * block.val + i.val) 1158

private def input (b : Bool) (block : Fin 19) (i : Fin 64) :=
  residueWord 26 b (batchResidue block i)

private def output (b : Bool) (block : Fin 19) (i : Fin 64) :=
  let x := batchResidue block i
  residueWord 26 b (if b then 2 * x % 1159 else x)

-- Prove the two control branches independently. Each packed word checks 64 residues,
-- with the final batch padded by repetitions of 1158.
private theorem disabled (block : Fin 19) :
    NativeGate.MapsWords optimized (input false block) (output false block) := by
  apply NativeGate.mapsWords_of_columns
  fin_cases block <;> decide +kernel

private theorem enabled (block : Fin 19) :
    NativeGate.MapsWords optimized (input true block) (output true block) := by
  apply NativeGate.mapsWords_of_columns
  fin_cases block <;> decide +kernel

/-- On a clean register the enable is preserved, the data is conditionally doubled modulo
1159, and all auxiliary wires are clean again. -/
theorem optimized_correct (b : Bool) (x : Fin 1159) :
    NativeGate.run optimized (residueWord 26 b x.val) =
      residueWord 26 b (if b then 2 * x.val % 1159 else x.val) := by
  let block : Fin 19 := ⟨x.val / 64, by lia⟩
  let i : Fin 64 := ⟨x.val % 64, Nat.mod_lt _ (by decide)⟩
  have hx : batchResidue block i = x.val := by
    simp only [batchResidue, block, i, Nat.div_add_mod]
    exact min_eq_left (by lia)
  cases b with
  | false => simpa only [input, output, hx] using disabled block i
  | true => simpa only [input, output, hx] using enabled block i

/-- The standalone comparator and adder satisfy the same clean-register specification. -/
theorem reference_correct (b : Bool) (x : Fin 1159) :
    NativeGate.run reference (residueWord 26 b x.val) =
      residueWord 26 b (if b then 2 * x.val % 1159 else x.val) := by
  rw [← run_optimized, optimized_correct]

/-- The optimized doubler satisfies the reusable multiplier contract. -/
theorem optimized_mul_two : ImplementsControlledModMul optimized 1159 2 :=
  ⟨by decide, optimized_correct⟩

/-- Controlled multiplication by four on the same 26 wires, with one shared enable. -/
def mulFour : List Gate := optimized ++ optimized

/-- Two clean doublings implement the multiplier for exponent index one. -/
theorem mulFour_correct : ImplementsControlledModMul mulFour 1159 4 :=
  optimized_mul_two.append optimized_mul_two

end DoublingCircuits
end QuantumProgram.Shor
