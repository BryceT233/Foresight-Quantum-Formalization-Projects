/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Examples.Shor.Optimization.Packed

/-!
# Certifying controlled modular multiplication directly against arithmetic

The packed execution is shared by the columns. For high wires, compare the whole column
to zero at once. Check each low bit on both branches of every residue.
-/

@[expose] public section

namespace QuantumProgram.Shor.NativeGate.Packed

/-- The expected physical bit on each lane, including scratch cleanup. -/
def checkColumn {n : ℕ} (u : ℕ) (N a : ℕ) (d : Fin n) : Bool :=
  let v := Packed.readCol (2 * N) u d
  if 2 * N ≤ 2 ^ d.val then v == 0 else
    (List.range N).all fun x =>
      (v.getLsbD (2 * x) == (2 * x).testBit d.val) &&
      (v.getLsbD (2 * x + 1) == (2 * (a * x % N) + 1).testBit d.val)

/-- Check the complete controlled multiplication table. -/
def checksMul {n : ℕ} (gs : List (NativeGate n)) (N a : ℕ) :=
  (List.finRange n).all (checkColumn (execute gs (2 * N)) N a)

theorem column_bit {n u N a : ℕ} {d : Fin n} (h : checkColumn u N a d)
    (b : Bool) (x : Fin N) :
    (readCol (2 * N) u d).getLsbD (2 * x.val + b.toNat) =
    (2 * (if b then a * x.val % N else x.val) + b.toNat).testBit d.val := by
  unfold checkColumn at h
  dsimp only at h
  split at h
  · rename_i hsize
    rw [beq_iff_eq.mp h]
    have hm := Nat.mod_lt (a * x.val) (Nat.zero_lt_of_lt x.isLt)
    have hlt : 2 * (if b then a * x.val % N else x.val) + b.toNat < 2 ^ d.val := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> lia
    rw [Nat.testBit_lt_two_pow hlt]
    simp
  · have hh := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt))
    cases b
    · exact beq_iff_eq.mp hh.1
    · exact beq_iff_eq.mp hh.2

/-- Acceptance establishes the arithmetic specification without assuming a reference circuit. -/
theorem implements_of_checksMul {n N a : ℕ} {gs : List (NativeGate n)}
    (fits : 2 * N ≤ 2 ^ n) (h : checksMul gs N a) :
    ImplementsControlledModMul gs N a := by
  refine ⟨fits, ?_⟩
  intro b x
  let j : Fin (2 * N) := ⟨2 * x.val + b.toNat, by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> lia⟩
  have lane : MatchesLane (outputs gs (2 * N)) j (run gs (residueWord n b x)) :=
    (inputColumns_matchesLane j).run gs
  rw [← unpack_execute] at lane
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let d : Fin n := ⟨i, hi⟩
  have hc := column_bit (List.all_eq_true.mp h d (List.mem_finRange d)) b x
  have hl := lane d
  simp only [unpack, Vector.getElem_ofFn] at hl
  refine hl.symm.trans ?_
  simpa only [j, d, residueWord, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] using hc

end QuantumProgram.Shor.NativeGate.Packed
