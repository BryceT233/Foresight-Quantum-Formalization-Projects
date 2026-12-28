/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
module

public import FQFP.QuantumProgram.Circuit.CliffordT.Basis
public import FQFP.QuantumProgram.Circuit.StraightLine.Fusion

/-!
# Cancellation modulo symmetries of native operands
-/

@[expose] public section

open Qudit

namespace QuantumProgram.CliffordT

variable {n : ℕ}

/-- Exchange just the controls, leaving the third operand fixed. -/
def reverseControls (r : Fin 3 ↪ Fin n) := (Equiv.swap (0 : Fin 3) 1).toEmbedding.trans r

/-- Exchanging the controls preserves the complete Toffoli operator. -/
theorem toffoli_reverseControls (r : Fin 3 ↪ Fin n) :
    (Instruction.mk .toffoli (reverseControls r)).program.toOperator =
      (Instruction.mk .toffoli r).program.toOperator := by
  apply (registerBasis (ZBasis 2) n).toBasis.ext
  intro x
  simp only [OrthonormalBasis.coe_toBasis, toffoli_basis]
  rw [mul_comm (x (r 0)) (x (r 1))]
  rfl

/-- A second presentation of an involution by its operand symmetry. -/
def Instruction.symmetric? : Instruction n → Option (Instruction n)
  | ⟨.swap, r⟩ => some ⟨.swap, Parametric.reverseWires r⟩
  | ⟨.toffoli, r⟩ => some ⟨.toffoli, reverseControls r⟩
  | _ => none

theorem Instruction.symmetric?_mul {g h : Instruction n} (hit : g.symmetric? = some h) :
    h.program.toOperator * g.program.toOperator = 1 := by
  obtain ⟨gate, r⟩ := g
  cases gate <;> cases hit
  · rw [toOperator_swap, Parametric.wireSwapOperator_reverse, ← toOperator_swap, swap_mul_self]
  · rw [toffoli_reverseControls, toffoli_mul_self]

/-- Cancel across commuting gates without changing the operand order of unmatched gates. -/
def cancelSymmetric? : StraightLine.RewriteRule (Instruction n) := fun g xs =>
  g.symmetric?.bind fun h =>
    StraightLine.fuseFirst? (fun j => if j = h then some [] else none) g.canPass xs

theorem cancelSymmetric?_spec (g : Instruction n) (xs ys : List (Instruction n))
    (hit : cancelSymmetric? g xs = some ys) :
    StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) ys (g :: xs) := by
  obtain ⟨h, he, hf⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨mid, tail, rfl, rfl, comm⟩ := StraightLine.fuseFirst?_eq_split hf
  have pair : StraightLine.RefinesCost Instruction.program (Instruction.isGate .t) [] [g, h] :=
    ⟨by rw [StraightLine.denote_nil, StraightLine.denote_pair, Instruction.symmetric?_mul he],
      by simp, Nat.zero_le _⟩
  exact pair.fuse_pair (fun j hj => Instruction.commute_of_canPass (comm j hj))

theorem weightedCost_cancelSymmetric_le (price : Instruction n → ℕ)
    (g : Instruction n) (xs ys : List (Instruction n)) (hit : cancelSymmetric? g xs = some ys) :
    StraightLine.weightedCost price ys ≤ StraightLine.weightedCost price (g :: xs) := by
  obtain ⟨h, _, hf⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨mid, tail, rfl, rfl, _⟩ := StraightLine.fuseFirst?_eq_split hf
  exact StraightLine.cost_fuse_pair_le (StraightLine.weightedCost_append price)
    (Nat.zero_le _)

end QuantumProgram.CliffordT
